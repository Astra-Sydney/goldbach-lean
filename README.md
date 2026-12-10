# goldbach-lean

[![Lean 4 Formal Verification CI](https://github.com/Astra-Sydney/goldbach-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/Astra-Sydney/goldbach-lean/actions/workflows/ci.yml)

基于 **Lean 4 (`v4.20.0`)** 构建的**零外部依赖、零 `sorry`、零 `native_decide`** 哥德巴赫猜想形式化证明与内核验证仓库，由 **GitHub Actions** 自动执行全量定理检查与公理审计。

## 核心形式化成果

### 1. 基础素数理论与模 6 彗星结构（`Goldbach/PrimeTheory.lean`）
- **最小素因子定理**（`exists_prime_dvd`）：任意 $n \ge 2$ 必有素因子。
- **欧几里得素数无穷定理**（`exists_prime_gt`）：对任意 $N$，存在素数 $p > N$（纯初等阶乘构造，零外部依赖）。
- **无穷多强/弱哥德巴赫数**（`exists_goldbach_gt`、`exists_weakGoldbach_gt`）。
- **模 6 分类与哥德巴赫彗星三条带约束**（`prime_mod_six`、`goldbach_mod_six_zero`、`goldbach_mod_six_two`、`goldbach_mod_six_four`）：严格证明素数 $p > 3$ 必满足 $p \equiv 1, 5 \pmod 6$，以及 $n \equiv 0, 2, 4 \pmod 6$ 对应的分解剩余类约束。
- **$6k \pm 1$ 轮筛素性检验器可靠性**（`isPrime_of_isPrimeWheel`）：较奇数试除法提速 3 倍的内核素性验证算法。

### 2. 定量哥德巴赫计数函数 $r_2(n)$（`Goldbach/Counting.lean`）
- 定义无序素数分解枚举器 `goldbachPairs` 与计数函数 `goldbachCount`。
- 完整证明可靠性（`goldbachPairs_sound`）、完备性（`goldbachPairs_complete`）以及精确充要刻画：
  - `goldbachCount_pos_iff : 0 < goldbachCount n ↔ IsGoldbach n`
  - `strongGoldbach_iff_count_pos : StrongGoldbachConjecture ↔ ∀ n, 4 ≤ n → IsEven n → 0 < goldbachCount n`
- 内核认证若干精确彗星计数（如 `goldbachCount 100 = 6`、`goldbachCount 500 = 13`、`goldbachCount 1000 = 28`）。

### 3. 素数阶梯归约与百万级内核认证（`Goldbach/PrimeLadder.lean` + `Verified.lean` + `WeakMillion.lean`）
- **一般归约定理**：
  - `strong_implies_weak`：强哥德巴赫 $\Rightarrow$ 弱哥德巴赫
  - `strong_implies_all_ge_six_weak`：强哥德巴赫 $\Rightarrow$ **所有**整数 $n \ge 6$（不分奇偶）均为三素数之和
  - `weak_implies_four_primes`：弱哥德巴赫 $\Rightarrow$ 所有偶数 $n \ge 8$ 均为四素数之和（`IsFourPrimes`）
  - `verifyPrimeLadder_sound`：形式化证明现代弱哥德巴赫计算证明中的核心 **Prime Ladder（素数阶梯）归约定理**——给定基础强哥德巴赫界 `GoldbachUpTo M` 与相邻跨步 $\le M - 4$ 的奇素数阶梯，即可将弱哥德巴赫认证一路推进至 `last_prime + M`。
- **已由 Lean 4 内核严格认证的里程碑（0 `sorry` / 0 `native_decide`）**：
  - `goldbach_up_to_4000 : GoldbachUpTo 4000`（40 个分段证书零重叠拼接）
  - **`weak_goldbach_up_to_1000000 : WeakGoldbachUpTo 1000000`**（通过 250 个奇素数阶梯认证从 7 到 **1,000,000** 的全部 499,997 个奇数！）
  - **`four_primes_up_to_1000000`**（认证从 8 到 **1,000,000** 的全部偶数为四素数之和）
  - `all_ge_6_up_to_4002_weak_goldbach`（认证 $6 \le n \le 4002$ 的全部整数为三素数之和）
  - 最小哥德巴赫素数记录精确最小性认证：$p(98)=19, p(220)=23, p(308)=31, p(556)=47, p(992)=73, p(2642)=103$

## 仓库结构

| 路径 | 作用 |
| --- | --- |
| `lean-toolchain` / `lakefile.toml` / `lake-manifest.json` | 锁定 `leanprover/lean4:v4.20.0` 与零依赖 Lake 配置 |
| `Goldbach/Basic.lean` | 素数、奇偶性、强/弱哥德巴赫猜想及区间验证核心定义 |
| `Goldbach/Primality.lean` | 平方根素性判别定理与 `isPrimeCheck` 可靠性/完备性证明 |
| `Goldbach/Theorems.lean` | 强推弱、奇偶性质、等价表述及零重叠区间拼接定理 |
| `Goldbach/PrimeTheory.lean` | 最小素因子、欧几里得素数无穷定理、模 6 约束及 $6k \pm 1$ 轮筛证明 |
| `Goldbach/Certificate.lean` | 见证表校验器与最小素数搜索引擎的可靠性与精确最小性证明 |
| `Goldbach/Counting.lean` | 哥德巴赫表示计数函数 $r_2(n)$ 可靠性、完备性与彗星值认证 |
| `Goldbach/PrimeLadder.lean` | 素数阶梯归约定理与四素数定理 |
| `Goldbach/WitnessData.lean` / `Goldbach/Verified.lean` | `[4, 4002]` 分段见证表与 `GoldbachUpTo 4000` 内核证明 |
| `Goldbach/LadderData.lean` / `Goldbach/WeakMillion.lean` | 250 素数阶梯数据与 `WeakGoldbachUpTo 1,000,000` 内核证明 |
| `Main.lean` | 编译为原生二进制的已验证 CLI 工具（`lake exe goldbach_check`） |
| `scripts/AuditAxioms.lean` | CI 公理审计脚本，禁止 `sorryAx` / `Lean.ofReduceBool` / 自定义公理 |
| `tools/` | 见证与素数阶梯生成器（`generate_witnesses.py`、`generate_ladder.py`）与静态检查 |
| `.github/workflows/ci.yml` | GitHub Actions 全量编译、内核证明检验、公理审计与 CLI 冒烟测试 |

## 扩展认证区间

使用 [generate_ladder.py](tools/generate_ladder.py) 或 [generate_witnesses.py](tools/generate_witnesses.py) 可继续生成更大的强哥德巴赫分段或素数阶梯模块，通过 PR 交由 GitHub Actions 的 Lean 4 内核自动验证并拼接。
