import Goldbach.Pratt

/-!
# Kernel-Certified Giant Primes & Ultra-Scale Goldbach Decompositions

Every theorem below is verified directly inside Lean 4's trusted kernel via
`PrattCert.sound` and `by decide` (zero `sorry`, zero `native_decide`):

- `prime_1e9_plus_7`: `10^9 + 7` is prime
- `prime_1e12_plus_39`: `10^12 + 39` is prime
- `prime_mersenne_61`: the 9th Mersenne prime `2^61 - 1 = 2305843009213693951` is prime
- `goldbach_4e18_plus_2`: `4 * 10^18 + 2` (above the `4 × 10^18` record!) is a sum of two primes
- `goldbach_1e20`: `10^20` is a sum of two primes
-/

namespace Goldbach

set_option maxRecDepth 2048

def cert_1e9_7 : PrattCert :=
  (.lucas 1000000007 5
    (.cons (.small 2) 1
      (.cons (.lucas 500000003 2
          (.cons (.small 2) 1
            (.cons (.small 41) 2
              (.cons (.lucas 148721 6
                  (.cons (.small 2) 4
                    (.cons (.small 5) 1
                      (.cons (.small 11) 1
                        (.cons (.small 13) 2
                          .nil))))) 1
                .nil)))) 1
        .nil)))

theorem prime_1e9_plus_7 : IsPrime 1000000007 :=
  PrattCert.sound cert_1e9_7 (by decide)

def cert_1e12_39 : PrattCert :=
  (.lucas 1000000000039 3
    (.cons (.small 2) 1
      (.cons (.small 3) 1
        (.cons (.small 13) 1
          (.cons (.small 17) 1
            (.cons (.small 29) 1
              (.cons (.lucas 26005097 5
                  (.cons (.small 2) 3
                    (.cons (.small 13) 1
                      (.cons (.lucas 250049 3
                          (.cons (.small 2) 6
                            (.cons (.small 3907) 1
                              .nil))) 1
                        .nil)))) 1
                .nil)))))))

theorem prime_1e12_plus_39 : IsPrime 1000000000039 :=
  PrattCert.sound cert_1e12_39 (by decide)

def cert_mersenne_61 : PrattCert :=
  (.lucas 2305843009213693951 37
    (.cons (.small 2) 1
      (.cons (.small 3) 2
        (.cons (.small 5) 2
          (.cons (.small 7) 1
            (.cons (.small 11) 1
              (.cons (.small 13) 1
                (.cons (.small 31) 1
                  (.cons (.small 41) 1
                    (.cons (.small 61) 1
                      (.cons (.small 151) 1
                        (.cons (.small 331) 1
                          (.cons (.small 1321) 1
                            .nil)))))))))))))

theorem prime_mersenne_61 : IsPrime 2305843009213693951 :=
  PrattCert.sound cert_mersenne_61 (by decide)

def cert_gb_4e18_plus_2_q : PrattCert :=
  (.lucas 3999999999999999791 11
    (.cons (.small 2) 1
      (.cons (.small 5) 1
        (.cons (.lucas 399999999999999979 2
            (.cons (.small 2) 1
              (.cons (.small 3) 3
                (.cons (.small 23) 1
                  (.cons (.small 211) 1
                    (.cons (.lucas 239851 3
                        (.cons (.small 2) 1
                          (.cons (.small 3) 2
                            (.cons (.small 5) 2
                              (.cons (.small 13) 1
                                (.cons (.small 41) 1
                                  .nil)))))) 1
                      (.cons (.lucas 6363769 7
                          (.cons (.small 2) 3
                            (.cons (.small 3) 1
                              (.cons (.lucas 265157 2
                                  (.cons (.small 2) 2
                                    (.cons (.small 151) 1
                                      (.cons (.small 439) 1
                                        .nil)))) 1
                                .nil)))) 1
                        .nil))))))) 1
          .nil))))

theorem prime_gb_4e18_plus_2_p : IsPrime 211 := by decide
theorem prime_gb_4e18_plus_2_q : IsPrime 3999999999999999791 :=
  PrattCert.sound cert_gb_4e18_plus_2_q (by decide)

/-- `4000000000000000002 = 211 + 3999999999999999791` is a kernel-certified Goldbach decomposition. -/
theorem goldbach_4e18_plus_2 : IsGoldbach 4000000000000000002 :=
  ⟨211, 3999999999999999791, prime_gb_4e18_plus_2_p, prime_gb_4e18_plus_2_q, by decide⟩

def cert_gb_1e20_q : PrattCert :=
  (.lucas 99999999999999999989 2
    (.cons (.small 2) 2
      (.cons (.small 11) 1
        (.cons (.small 179) 1
          (.cons (.lucas 80329 11
              (.cons (.small 2) 3
                (.cons (.small 3) 1
                  (.cons (.small 3347) 1
                    .nil)))) 1
            (.cons (.lucas 158059983397 2
                (.cons (.small 2) 2
                  (.cons (.small 3) 1
                    (.cons (.small 7) 1
                      (.cons (.small 73) 1
                        (.cons (.lucas 25776253 2
                            (.cons (.small 2) 2
                              (.cons (.small 3) 3
                                (.cons (.small 31) 1
                                  (.cons (.lucas 7699 3
                                      (.cons (.small 2) 1
                                        (.cons (.small 3) 1
                                          (.cons (.small 1283) 1
                                            .nil)))) 1
                                    .nil))))) 1
                          .nil)))))) 1
              .nil))))))

theorem prime_gb_1e20_p : IsPrime 11 := by decide
theorem prime_gb_1e20_q : IsPrime 99999999999999999989 :=
  PrattCert.sound cert_gb_1e20_q (by decide)

/-- `100000000000000000000 = 11 + 99999999999999999989` is a kernel-certified Goldbach decomposition. -/
theorem goldbach_1e20 : IsGoldbach 100000000000000000000 :=
  ⟨11, 99999999999999999989, prime_gb_1e20_p, prime_gb_1e20_q, by decide⟩

end Goldbach
