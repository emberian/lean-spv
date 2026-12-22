#!/usr/bin/env python3
"""Run compute shaders on a Vulkan driver and compare the buffer they leave with the expected one.

    leanspv-emit --diff <seed> <count> DIR && python3 tests/vulkan_run.py DIR [--device NAME]

For every `x.spv` in DIR: binding 0 is a storage buffer filled from `x.in`; three workgroups are
dispatched; the buffer must then equal `x.out`. NAME selects the device by a part of its name; the
default is the first one with 64-bit integers. Exit status 3 means that there is no such device.
"""
import argparse, ctypes as C, pathlib, sys

u32, u64, ptr = C.c_uint32, C.c_uint64, C.c_void_p


def struct(name, *fields):
    return type(name, (C.Structure,), {"_fields_": list(fields)})


HEAD = [("sType", u32), ("pNext", ptr)]
AppInfo = struct("AppInfo", *HEAD, ("app", C.c_char_p), ("appv", u32), ("eng", C.c_char_p), ("engv", u32), ("api", u32))
InstanceCI = struct("InstanceCI", *HEAD, ("flags", u32), ("app", C.POINTER(AppInfo)), ("nl", u32), ("l", ptr), ("ne", u32), ("e", ptr))
QueueCI = struct("QueueCI", *HEAD, ("flags", u32), ("family", u32), ("count", u32), ("prio", C.POINTER(C.c_float)))
DeviceCI = struct("DeviceCI", *HEAD, ("flags", u32), ("nq", u32), ("q", C.POINTER(QueueCI)), ("nl", u32), ("l", ptr), ("ne", u32), ("e", ptr), ("features", ptr))
BufferCI = struct("BufferCI", *HEAD, ("flags", u32), ("size", u64), ("usage", u32), ("sharing", u32), ("nf", u32), ("f", ptr))
MemReq = struct("MemReq", ("size", u64), ("align", u64), ("types", u32))
MemAI = struct("MemAI", *HEAD, ("size", u64), ("type", u32))
ShaderCI = struct("ShaderCI", *HEAD, ("flags", u32), ("size", C.c_size_t), ("code", ptr))
Binding = struct("Binding", ("binding", u32), ("type", u32), ("count", u32), ("stages", u32), ("samplers", ptr))
SetLayoutCI = struct("SetLayoutCI", *HEAD, ("flags", u32), ("n", u32), ("b", C.POINTER(Binding)))
LayoutCI = struct("LayoutCI", *HEAD, ("flags", u32), ("n", u32), ("sets", C.POINTER(u64)), ("np", u32), ("p", ptr))
StageCI = struct("StageCI", *HEAD, ("flags", u32), ("stage", u32), ("module", u64), ("name", C.c_char_p), ("spec", ptr))
PipelineCI = struct("PipelineCI", *HEAD, ("flags", u32), ("stage", StageCI), ("layout", u64), ("base", u64), ("index", C.c_int32))
PoolSize = struct("PoolSize", ("type", u32), ("count", u32))
PoolCI = struct("PoolCI", *HEAD, ("flags", u32), ("max", u32), ("n", u32), ("sizes", C.POINTER(PoolSize)))
SetAI = struct("SetAI", *HEAD, ("pool", u64), ("n", u32), ("layouts", C.POINTER(u64)))
BufferInfo = struct("BufferInfo", ("buffer", u64), ("offset", u64), ("range", u64))
Write = struct("Write", *HEAD, ("set", u64), ("binding", u32), ("elem", u32), ("n", u32), ("type", u32), ("image", ptr), ("buffer", C.POINTER(BufferInfo)), ("texel", ptr))
CmdPoolCI = struct("CmdPoolCI", *HEAD, ("flags", u32), ("family", u32))
CmdAI = struct("CmdAI", *HEAD, ("pool", u64), ("level", u32), ("n", u32))
BeginInfo = struct("BeginInfo", *HEAD, ("flags", u32), ("inherit", ptr))
Barrier = struct("Barrier", *HEAD, ("src", u32), ("dst", u32))
SubmitInfo = struct("SubmitInfo", *HEAD, ("nw", u32), ("w", ptr), ("stages", ptr), ("n", u32), ("cmds", C.POINTER(ptr)), ("ns", u32), ("s", ptr))
FenceCI = struct("FenceCI", *HEAD, ("flags", u32))


class Gpu:
    def __init__(self, want):
        self.vk = C.CDLL("libvulkan.so.1")
        app = AppInfo(sType=0, app=b"vulkan_run", api=(1 << 22) | (2 << 12))
        self.instance = self.create("vkCreateInstance", InstanceCI(sType=1, app=C.pointer(app)), ptr, on=())
        n = u32()
        self.vk.vkEnumeratePhysicalDevices(self.instance, C.byref(n), None)
        devices = (ptr * n.value)()
        self.vk.vkEnumeratePhysicalDevices(self.instance, C.byref(n), devices)
        self.name = None
        for d in map(ptr, devices):
            props, features = (C.c_uint8 * 4096)(), (u32 * 55)()
            self.vk.vkGetPhysicalDeviceProperties(d, props)
            self.vk.vkGetPhysicalDeviceFeatures(d, features)
            name = bytes(props[20:276]).split(b"\0")[0].decode()
            SHADER_INT64 = 40
            if features[SHADER_INT64] and (want or "").lower() in name.lower():
                self.name, self.phys = name, d
                break
        if self.name is None:
            return
        self.vk.vkGetPhysicalDeviceQueueFamilyProperties(self.phys, C.byref(n), None)
        families = (u32 * (6 * n.value))()
        self.vk.vkGetPhysicalDeviceQueueFamilyProperties(self.phys, C.byref(n), families)
        self.family = next(i for i in range(n.value) if families[6 * i] & 2)
        prio, enable = C.c_float(1), (u32 * 55)()
        enable[SHADER_INT64] = 1
        q = QueueCI(sType=2, family=self.family, count=1, prio=C.pointer(prio))
        self.device = self.create("vkCreateDevice", DeviceCI(sType=3, nq=1, q=C.pointer(q), features=C.addressof(enable)), ptr, on=(self.phys,))
        self.queue = ptr()
        self.vk.vkGetDeviceQueue(self.device, self.family, 0, C.byref(self.queue))
        b = Binding(0, 7, 1, 0x20, None)
        self.set_layout = self.make("DescriptorSetLayout", SetLayoutCI(sType=32, n=1, b=C.pointer(b)))
        self.layout = self.make("PipelineLayout", LayoutCI(sType=30, n=1, sets=C.pointer(self.set_layout)))
        self.cmd_pool = self.make("CommandPool", CmdPoolCI(sType=39, family=self.family))

    def check(self, r, what):
        if r != 0:
            raise RuntimeError(f"{what}: VkResult {C.c_int32(r).value}")

    def create(self, fn, info, handle, on):
        h = handle()
        self.check(getattr(self.vk, fn)(*on, C.byref(info), None, C.byref(h)), fn)
        return h

    def make(self, kind, info):
        return self.create(f"vkCreate{kind}", info, u64, (self.device,))

    def destroy(self, kind, h):
        getattr(self.vk, f"vkDestroy{kind}")(self.device, h, None)

    def run(self, code, data, groups):
        vk, dev = self.vk, self.device
        buffer = self.make("Buffer", BufferCI(sType=12, size=len(data), usage=0x20))
        req = MemReq()
        vk.vkGetBufferMemoryRequirements(dev, buffer, C.byref(req))
        mem_props = (u32 * 130)()
        vk.vkGetPhysicalDeviceMemoryProperties(self.phys, mem_props)
        VISIBLE_COHERENT = 6
        kind = next(i for i in range(mem_props[0]) if req.types >> i & 1 and mem_props[1 + 2 * i] & VISIBLE_COHERENT == VISIBLE_COHERENT)
        memory = u64()
        self.check(vk.vkAllocateMemory(dev, C.byref(MemAI(sType=5, size=req.size, type=kind)), None, C.byref(memory)), "allocate")
        self.check(vk.vkBindBufferMemory(dev, buffer, memory, u64(0)), "bind")
        p = ptr()
        self.check(vk.vkMapMemory(dev, memory, u64(0), u64(len(data)), 0, C.byref(p)), "map")
        C.memmove(p, data, len(data))
        words = C.create_string_buffer(code, len(code))
        module = self.make("ShaderModule", ShaderCI(sType=16, size=len(code), code=C.addressof(words)))
        stage = StageCI(sType=18, stage=0x20, module=module, name=b"main")
        info, pipeline = PipelineCI(sType=29, stage=stage, layout=self.layout, index=-1), u64()
        self.check(vk.vkCreateComputePipelines(dev, u64(0), 1, C.byref(info), None, C.byref(pipeline)), "pipeline")
        size = PoolSize(7, 1)
        pool = self.make("DescriptorPool", PoolCI(sType=33, max=1, n=1, sizes=C.pointer(size)))
        dset = u64()
        self.check(vk.vkAllocateDescriptorSets(dev, C.byref(SetAI(sType=34, pool=pool, n=1, layouts=C.pointer(self.set_layout))), C.byref(dset)), "set")
        bi = BufferInfo(buffer, 0, len(data))
        vk.vkUpdateDescriptorSets(dev, 1, C.byref(Write(sType=35, set=dset, n=1, type=7, buffer=C.pointer(bi))), 0, None)
        cmd = ptr()
        self.check(vk.vkAllocateCommandBuffers(dev, C.byref(CmdAI(sType=40, pool=self.cmd_pool, n=1)), C.byref(cmd)), "command buffer")
        self.check(vk.vkBeginCommandBuffer(cmd, C.byref(BeginInfo(sType=42, flags=1))), "begin")
        vk.vkCmdBindPipeline(cmd, 1, pipeline)
        vk.vkCmdBindDescriptorSets(cmd, 1, self.layout, 0, 1, C.byref(dset), 0, None)
        vk.vkCmdDispatch(cmd, groups, 1, 1)
        # shader writes become visible to the host
        vk.vkCmdPipelineBarrier(cmd, 0x800, 0x4000, 0, 1, C.byref(Barrier(sType=46, src=0x40, dst=0x2000)), 0, None, 0, None)
        self.check(vk.vkEndCommandBuffer(cmd), "end")
        fence = self.make("Fence", FenceCI(sType=8))
        self.check(vk.vkQueueSubmit(self.queue, 1, C.byref(SubmitInfo(sType=4, n=1, cmds=C.pointer(cmd))), fence), "submit")
        self.check(vk.vkWaitForFences(dev, 1, C.byref(fence), 1, u64(20 * 10**9)), "wait")
        out = C.string_at(p, len(data))
        self.destroy("Fence", fence)
        vk.vkFreeCommandBuffers(dev, self.cmd_pool, 1, C.byref(cmd))
        for k, h in (("DescriptorPool", pool), ("Pipeline", pipeline), ("ShaderModule", module), ("Buffer", buffer)):
            self.destroy(k, h)
        vk.vkFreeMemory(dev, memory, None)
        return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("dir", type=pathlib.Path)
    ap.add_argument("--device")
    args = ap.parse_args()
    try:
        gpu = Gpu(args.device)
    except OSError as e:
        print(f"no Vulkan loader: {e}")
        return 3
    if gpu.name is None:
        print("no device with 64-bit integers and that name")
        return 3
    cases = sorted(args.dir.glob("*.spv"))
    bad = changed = 0
    for c in cases:
        before, want = c.with_suffix(".in").read_bytes(), c.with_suffix(".out").read_bytes()
        got = gpu.run(c.read_bytes(), before, 3)
        changed += before != want
        if got != want:
            bad += 1
            i = next(i for i in range(0, len(want), 8) if got[i:i + 8] != want[i:i + 8])
            print(f"{c.name}: element {i // 8} is {got[i:i + 8][::-1].hex()}, expected {want[i:i + 8][::-1].hex()}")
    print(f"{gpu.name}: {len(cases) - bad} of {len(cases)} shaders left the expected buffer ({changed} change it)")
    return 1 if bad or not cases else 0


if __name__ == "__main__":
    sys.exit(main())
