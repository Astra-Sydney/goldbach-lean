# goldbach-lean

[![Lean 4 Formal Verification CI](https://github.com/Astra-Sydney/goldbach-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/Astra-Sydney/goldbach-lean/actions/workflows/ci.yml)

基于 **Lean 4 (`v4.20.0`)** 构建的**零外部依赖、零 `sorry`、零 `native_decide`** 哥德巴赫猜想形式化证明与内核验证仓库，由 **GitHub Actions** 自动执行全量定理检查与 38 项主定理的严格公理审计。

## 核心形式化成果

### 1. Schnirelmann 加法基定理与 Goldbach 归约（`Goldbach/Schnirelmann.lean`）
从零对任意自然数子集 `A B : Nat → Prop` 完整形式化了 1930 年 Schnirelmann 历史性哥德巴赫突破的加性组合核心：
- **Schnirelmann 半密度定理**（`schnirelmann_half_density`、`sumset_univ_of_density_sum_ge_one`）：$A(n) + B(n) \ge n \implies n \in A + B$；全局 $\sigma(A) + \sigma(B) \ge 1 \implies A + B = \mathbb{N}$。
- **Schnirelmann 密度不等式**（`schnirelmann_density_ineq`）：精确有理整数形式的 $\sigma(A + B) \ge \sigma(A) + \sigma(B) - \sigma(A)\sigma(B)$。
- **Bernoulli 不等式与 Schnirelmann 加法基定理**（`bernoulli_nat`、`schnirelmann_basis_theorem`）：任意满足 $0 \in A$ 且 $\sigma(A) \ge p/q > 0$ 的集合必为阶数 $\le 2q$ 的有限加法基。
- **Goldbach–Schnirelmann 归约主定理**（`schnirelmann_goldbach_bridge`）：若 `TwoPrimeSet = {0, 1} ∪ P ∪ (P + P)` 具备正密度 $p/q > 0$，则**所有**整数 $n \ge 2$ 均为至多 $4q + 1$ 个素数之和。

### 2. 欧几里得引理、Lucas 素性定理与 Pratt 素性证书（`Goldbach/Pratt.lean` + `GiantPrimes.lean`）
不依赖任何整数/群论外部库，纯自然数从第一性原理证明：
- **欧几里得引理**（`prime_dvd_mul`）、**有限抽屉原理**（`pigeonhole`）、**Lucas 费马小定理逆定理**（`lucas_primality`）。
- **二进制模幂正确性**（`powMod_eq`）与**递归 Pratt 素性证书可靠性**（`PrattCert.sound`），将内核素性检验从 $O(\sqrt{p})$ 降至 $O(\log p)$。
- **内核认证的巨素数与超大规模哥德巴赫分解**：
  - `prime_1e9_plus_7`（$10^9 + 7$）、`prime_1e12_plus_39`（$10^{12} + 39$）
  - `prime_mersenne_61`（第 9 个梅森素数 $2^{61} - 1 = 2305843009213693951$）
  - `goldbach_4e18_plus_2`：$4 \times 10^{18} + 2 = 211 + 3999999999999999791$（跨越 $4 \times 10^{18}$ 穷举界！）
  - `goldbach_1e20`：$10^{20} = 11 + 99999999999999999989$（21 位偶数的纯内核认证分解）

### 3. 基础素数理论、彗星计数 $r_2(n)$ 与百万级弱哥德巴赫认证
- **基础素数理论**（`Goldbach/PrimeTheory.lean`）：最小素因子、欧几里得素数无穷定理（`exists_prime_gt`）、模 6 哥德巴赫彗星三条带约束、$6k \pm 1$ 轮筛可靠性（`isPrime_of_isPrimeWheel`）。
- **定量计数函数 $r_2(n)$**（`Goldbach/Counting.lean`）：无序分解对枚举与计数函数可靠性/完备性证明及 `goldbachCount_pos_iff`。
- **素数阶梯归约与百万级认证**（`Goldbach/PrimeLadder.lean`、`Verified.lean`、`WeakMillion.lean`）：
  - `goldbach_up_to_4000 : GoldbachUpTo 4000` + 精确最小素数记录认证 $p(2642) = 103$
  - `weak_goldbach_up_to_1000000 : WeakGoldbachUpTo 1000000`（全部 499,997 个奇数 $7 \le n \le 1{,}000{,}000$ 均为三素数之和）
  - `four_primes_up_to_1000000`（全部偶数 $8 \le n \le 1{,}000{,}000$ 均为四素数之和）

## 仓库结构

| 路径 | 作用 |
| --- | --- |
| `lean-toolchain` / `lakefile.toml` / `lake-manifest.json` | 锁定 `leanprover/lean4:v4.20.0` 与零依赖 Lake 配置 |
| `Goldbach/Basic.lean` / `Primality.lean` / `Theorems.lean` | 核心定义、素性试除等价证明、强推弱与零重叠区间拼接 |
| `Goldbach/PrimeTheory.lean` | 最小素因子、欧几里得无穷素数、模 6 约束与 $6k \pm 1$ 轮筛证明 |
| `Goldbach/Schnirelmann.lean` | Schnirelmann 半密度/密度不等式/加法基定理与 Goldbach 归约 |
| `Goldbach/Pratt.lean` / `GiantPrimes.lean` | 欧几里得引理、Lucas–Pratt 素性证书与 $10^{20}$ 级内核认证 |
| `Goldbach/Certificate.lean` / `Counting.lean` / `PrimeLadder.lean` | 证书校验、最小素数搜索、彗星计数 $r_2(n)$ 与素数阶梯归约 |
| `Goldbach/Verified.lean` / `WeakMillion.lean` | `GoldbachUpTo 4000`、`WeakGoldbachUpTo 1000000` 与四素数认证 |
| `Main.lean` / `scripts/AuditAxioms.lean` / `tools/` | 原生 CLI 验证器、38 项主定理公理审计与证书生成工具 |
| `.github/workflows/ci.yml` | GitHub Actions 自动编译、内核证明检验、公理审计与 CLI 测试 |
