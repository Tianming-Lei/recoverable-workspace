# 复现实验与核对论文结果

[中文主页](../README.zh-CN.md) · [中文论文](../paper/zh-CN.md) · [English](../REPRODUCE.md)

## 从干净副本开始

下载仓库 ZIP 并解压，进入含有 verify.py 和 SHA256SUMS 的目录。命令均从该目录执行。使用 Python 3.10 或更高版本，保持断言启用。不要加 -O。验证程序使用标准库，在临时目录生成新结果，再与 data/ 对比。

| 命令 | 需要的环境 | 通过时能说明什么 |
|---|---|---|
| `python tests/integrity.py` | Python | 逐文件匹配清单。会报告新增、缺失和变化，忽略 .git |
| `python verify.py math` | Python | 小模型计数、反例及规模计算可复现 |
| `python verify.py native` | C++20 编译器，约 1.2 GiB 可用内存 | 三个驱动重新编译并运行，重新生成实验表 |
| `python verify.py lean` | Lean 4.36.0 和已编译的 Mathlib | 检查证明文件，核对 12 项公理依赖报告 |
| `python verify.py all` | 上述全部 | 顺序执行 math、native 和 lean。完整性检查另行运行 |

Windows x64 安装 Visual Studio 2022 C++ 构建工具后，也可以从普通 PowerShell 使用以下包装脚本。第二条命令要求先配置 Lean。

~~~powershell
.\tests\windows.cmd native
.\tests\windows.cmd all
~~~

在已配置的 Mathlib 项目下，可用下列命令运行证明。把路径替换为本仓库脚本的绝对路径。

~~~sh
lake env python /path/to/recoverable-workspace/verify.py lean
~~~

测试所用 Mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。也可用 LEAN 指定可执行文件，LEAN_PATH 指向编译好的库及依赖目录。GitHub 自动测试覆盖 math 与 native。Lean 需要单独复核。

## 怎样读表

1. [sessions.csv](../data/sessions.csv) 中的 distinct 是一次会话不同写地址数，reads 和 writes 是总加载和存储次数。maxRead、maxWrite 是单次操作最大探测数。方法 V 对应较紧凑的窗口，F87 为原有规划器。P 是规模参数。基线行的 0 表示不适用。
2. [group.csv](../data/group.csv) 给出逐位对照的每次会话。paid 应等于 a + Z + W，price 不得超过 B。独立对照器会保存额外数组，这些空间用于测试。不要把对照器的空间当作算法所需的寄存器。
3. [witness.csv](../data/witness.csv) 中 shape 依次表示全相同、地址秩、前部集中上升、阶梯。overwrite 与 readback 是第二次整批覆盖及随后读回的探测次数。每次加载与存储各收费一次。
4. [budgets.csv](../data/budgets.csv)、[scale.csv](../data/scale.csv) 和 [paths.csv](../data/paths.csv) 是大整数或符号计算，没有分配同等规模的物理数组。

下面的独立片段可核对有限例子和实验总量，无需编译。它只读归档数据。要重新生成数据请运行 native。

~~~python
from pathlib import Path
import csv

def rows(name):
    with (Path("data") / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))

matrix, groups, witness = map(rows, ("sessions.csv", "group.csv", "witness.csv"))
assert (len(matrix), len(groups), len(witness)) == (1935, 1874, 8)
assert sum(int(r["operations"]) for r in matrix) + sum(
    int(r["calls"]) for r in groups + witness) == 6295790
assert all(int(r["paid"]) == sum(int(r[k]) for k in ("a", "Z", "W")) for r in groups)
for method in ("fast", "scan"):
    sample = [r for r in witness if r["method"] == method]
    print(method, {int(r["addresses"]) for r in sample},
          max(int(r["overwrite"]) for r in sample))
~~~

预期快窗口输出 3,111 和 5,760，慢扫输出 2,047 和 167,732,708。2,062 来自数学排除证明，不能从 CSV 最大值中读出。

只比较同一批输入时，请看 [matrix.json](../data/matrix.json) 的 comparable 字段。112 组输入的累计占址为窗口 V 23,940，分组 P=1 为 27,902，P=16 为 25,704。放宽预算改善了分组方案，在这批输入上仍未超过 V。

若发现不同结果，请保留版本、系统、编译器、命令和首条失败记录。公开反馈前请删去邮箱、私人路径、访问令牌等信息。更详细的生成规则见[实验字段说明](experiments.md)。
