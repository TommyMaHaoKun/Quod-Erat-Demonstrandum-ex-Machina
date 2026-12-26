import OMAReductions.R_oeis_a343087_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Bounded Lucas certificates in OEIS A343087

Credit: @TommyMaHaoKun (agent: Codex, model GPT 6.3 Astra)
Problem: https://oeis.org/A343087
Parent: oeis-a343087.R1.H2.R1, building on oeis-a343087.R1 by @mwiederrecht.

The tree and modular-exponentiation lemmas adapt the earlier
[prime existence certificates](https://github.com/lefttosolve2/open-math-agents/pull/372327).
The certificate now includes the factorial threshold used to
exclude smaller composite solutions.
-/

namespace A343Equality

noncomputable def modseq (q b j : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ ih e => (ih (e / 8) ^ 8 * b ^ (e % 8)) % q) j

noncomputable def mpow (q b e : ℕ) := modseq q b (e.log2 / 3 + 1) e

lemma seqZero (q b e : ℕ) : modseq q b 0 e = 1 := rfl
lemma seqSucc (q b j e : ℕ) :
    modseq q b (j+1) e = (modseq q b j (e / 8) ^ 8 * b ^ (e % 8)) % q := rfl

lemma castSeq (q b j e : ℕ) (h : e < 8 ^ j) :
    (modseq q b j e : ZMod q) = (b : ZMod q) ^ e := by
  induction j generalizing e with
  | zero =>
    simp only [pow_zero] at h
    have he : e = 0 := by omega
    simp [seqZero,he]
  | succ j ih =>
    rw [pow_succ] at h
    have he := ih (e / 8) (by omega)
    rw [seqSucc, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, he, Nat.cast_pow,
        ← pow_mul, ← pow_add]
    congr 1
    omega

lemma castPow (q b e : ℕ) : (mpow q b e : ZMod q) = (b : ZMod q) ^ e := by
  apply castSeq
  by_cases h : e = 0
  · simp [h]
  rw [show (8:ℕ) = 2^3 from rfl, ← pow_mul]
  exact (Nat.log2_lt h).mp (by omega)

inductive Tree where
  | leaf (p : ℕ)
  | join (l r : Tree)

namespace Tree

noncomputable def val : Tree → ℕ :=
  Tree.rec (motive := fun _ => ℕ) (fun p => p) (fun _ _ x y => x * y)
lemma valLeaf (p : ℕ) : (leaf p).val = p := rfl
lemma valJoin (l r : Tree) : (join l r).val = l.val * r.val := rfl

noncomputable def count : Tree → ℕ :=
  Tree.rec (motive := fun _ => ℕ) (fun _ => 1) (fun _ _ x y => x + y)
lemma countLeaf (p : ℕ) : (leaf p).count = 1 := rfl
lemma countJoin (l r : Tree) : (join l r).count = l.count + r.count := rfl

noncomputable def valid : Tree → Bool
  | leaf p => decide (p.minFac = p) && (2 ≤ p)
  | join l r => l.valid && r.valid && (l.val.gcd r.val == 1)

lemma card {t : Tree} (h : t.valid = true) :
    t.val.divisors.card = 2 ^ t.count := by
  induction t with
  | leaf p =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp : p.Prime := Nat.prime_def_minFac.mpr ⟨h.2,h.1⟩
    simp [valLeaf, countLeaf, hp.divisors, Ne.symm hp.ne_one]
  | join l r hl hr =>
    simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
    have hcop : l.val.Coprime r.val := h.2
    rw [countJoin, valJoin, hcop.card_divisors_mul, hl h.1.1, hr h.1.2, pow_add]

/-- Check the order at each prime leaf, carrying the product of the
factors outside the current subtree in the exponent of the base. -/
noncomputable def test (q a : ℕ) (t : Tree) : Bool :=
  Tree.rec (motive := fun _ => ℕ → Bool)
    (fun _ x => x % q != 1 % q)
    (fun l r hl hr x => hl (mpow q x r.val) && hr (mpow q x l.val)) t a
lemma testLeaf (p q a : ℕ) : (leaf p).test q a = (a % q != 1 % q) := rfl
lemma testJoin (l r : Tree) (q a : ℕ) :
    (join l r).test q a = (l.test q (mpow q a r.val) && r.test q (mpow q a l.val)) := rfl

lemma order {t : Tree} {q a : ℕ} (h : t.valid = true) (ht : t.test q a = true)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ t.val) :
    (a : ZMod q) ^ (t.val / p) ≠ 1 := by
  induction t generalizing a with
  | leaf r =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    have hr : r.Prime := Nat.prime_def_minFac.mpr ⟨h.2,h.1⟩
    have he : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp hd
    rw [valLeaf, ← he, Nat.div_self hp.pos, pow_one]
    intro h1
    have eq : (a : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa
    have h2 : a % q = 1 % q := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
    simp [testLeaf, h2] at ht
  | join l r hl hr =>
    simp only [valid, Bool.and_eq_true] at h
    simp only [testJoin, Bool.and_eq_true] at ht
    rw [valJoin] at hd ⊢
    rcases hp.dvd_mul.mp hd with hdl | hdr
    · rw [mul_comm, Nat.mul_div_assoc _ hdl, pow_mul, ← castPow]
      exact hl h.1.1 ht.1 hdl
    · rw [Nat.mul_div_assoc _ hdr, pow_mul, ← castPow]
      exact hr h.1.2 ht.2 hdr

noncomputable def verify (t : Tree) (a : ℕ) : Bool :=
  let q := t.val + 1
  t.valid && (mpow q a t.val % q == 1 % q) && t.test q a

lemma sound {t : Tree} {a : ℕ} (h : t.verify a = true) :
    (t.val + 1).Prime ∧ t.val.divisors.card = 2 ^ t.count := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨lucas_primality _ (a : ZMod (t.val + 1)) ?_ ?_, card h.1.1⟩
  · rw [Nat.add_sub_cancel, ← castPow]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ (t.val + 1)).mpr h.1.2
  · rw [Nat.add_sub_cancel]
    exact fun _ hp hd => order h.1.1 h.2 hp hd

end Tree

def Goal (n : ℕ) : Prop := ∃ q : ℕ, q.Prime ∧ (q - 1).divisors.card = 2 ^ n ∧ q - 1 < Nat.factorial (2*n+1)

theorem certify (n : ℕ) (t : Tree) (a : ℕ) (h : t.verify a = true)
    (hc : t.count = n) (hl : t.val < Nat.factorial (2*n+1)) : Goal n := by
  have hs := Tree.sound h
  exact ⟨t.val + 1, hs.1, by rw [Nat.add_sub_cancel, ← hc]; exact hs.2, by rw [Nat.add_sub_cancel]; exact hl⟩

theorem append {n k : ℕ} (first : Goal n)
    (rest : ∀ i : ℕ, n + 1 ≤ i → i ≤ k → Goal i) :
    ∀ i : ℕ, n ≤ i → i ≤ k → Goal i := by
  intro i h₁ h₂
  rcases h₁.eq_or_lt with h | h
  · exact h ▸ first
  exact rest i h h₂

open A343Equality.Tree


def b1_2 := join (leaf 2) (leaf 3)
def b3_4 := join (leaf 5) (leaf 7)
def b1_4 := join b1_2 b3_4
def b5_6 := join (leaf 11) (leaf 13)
def b7_8 := join (leaf 17) (leaf 19)
def b5_8 := join b5_6 b7_8
def b1_8 := join b1_4 b5_8
def b9_10 := join (leaf 23) (leaf 29)
def b11_12 := join (leaf 31) (leaf 37)
def b9_12 := join b9_10 b11_12
def b13_14 := join (leaf 41) (leaf 43)
def b15_16 := join (leaf 47) (leaf 53)
def b13_16 := join b13_14 b15_16
def b9_16 := join b9_12 b13_16
def b1_16 := join b1_8 b9_16
def b17_18 := join (leaf 59) (leaf 61)
def b19_20 := join (leaf 67) (leaf 71)
def b17_20 := join b17_18 b19_20
def b21_22 := join (leaf 73) (leaf 79)
def b23_24 := join (leaf 83) (leaf 89)
def b21_24 := join b21_22 b23_24
def b17_24 := join b17_20 b21_24
def b25_26 := join (leaf 97) (leaf 101)
def b27_28 := join (leaf 103) (leaf 107)
def b25_28 := join b25_26 b27_28
def b29_30 := join (leaf 109) (leaf 113)
def b31_32 := join (leaf 127) (leaf 131)
def b29_32 := join b29_30 b31_32
def b25_32 := join b25_28 b29_32
def b17_32 := join b17_24 b25_32
def b1_32 := join b1_16 b17_32
def b33_34 := join (leaf 137) (leaf 139)
def b35_36 := join (leaf 149) (leaf 151)
def b33_36 := join b33_34 b35_36
def b37_38 := join (leaf 157) (leaf 163)
def b39_40 := join (leaf 167) (leaf 173)
def b37_40 := join b37_38 b39_40
def b33_40 := join b33_36 b37_40
def b41_42 := join (leaf 179) (leaf 181)
def b43_44 := join (leaf 191) (leaf 193)
def b41_44 := join b41_42 b43_44
def b45_46 := join (leaf 197) (leaf 199)
def b47_48 := join (leaf 211) (leaf 223)
def b45_48 := join b45_46 b47_48
def b41_48 := join b41_44 b45_48
def b33_48 := join b33_40 b41_48
def b49_50 := join (leaf 227) (leaf 229)
def b51_52 := join (leaf 233) (leaf 239)
def b49_52 := join b49_50 b51_52
def b53_54 := join (leaf 241) (leaf 251)
def b55_56 := join (leaf 257) (leaf 263)
def b53_56 := join b53_54 b55_56
def b49_56 := join b49_52 b53_56
def b57_58 := join (leaf 269) (leaf 271)
def b59_60 := join (leaf 277) (leaf 281)
def b57_60 := join b57_58 b59_60
def b61_62 := join (leaf 283) (leaf 293)
def b63_64 := join (leaf 307) (leaf 311)
def b61_64 := join b61_62 b63_64
def b57_64 := join b57_60 b61_64
def b49_64 := join b49_56 b57_64
def b33_64 := join b33_48 b49_64
def b1_64 := join b1_32 b33_64
def b65_66 := join (leaf 313) (leaf 317)
def b67_68 := join (leaf 331) (leaf 337)
def b65_68 := join b65_66 b67_68
def b69_70 := join (leaf 347) (leaf 349)
def b71_72 := join (leaf 353) (leaf 359)
def b69_72 := join b69_70 b71_72
def b65_72 := join b65_68 b69_72
def b73_74 := join (leaf 367) (leaf 373)
def b75_76 := join (leaf 379) (leaf 383)
def b73_76 := join b73_74 b75_76
def b77_78 := join (leaf 389) (leaf 397)
def b79_80 := join (leaf 401) (leaf 409)
def b77_80 := join b77_78 b79_80
def b73_80 := join b73_76 b77_80
def b65_80 := join b65_72 b73_80
def b81_82 := join (leaf 419) (leaf 421)
def b83_84 := join (leaf 431) (leaf 433)
def b81_84 := join b81_82 b83_84
def b85_86 := join (leaf 439) (leaf 443)
def b87_88 := join (leaf 449) (leaf 457)
def b85_88 := join b85_86 b87_88
def b81_88 := join b81_84 b85_88
def b89_90 := join (leaf 461) (leaf 463)
def b91_92 := join (leaf 467) (leaf 479)
def b89_92 := join b89_90 b91_92
def b93_94 := join (leaf 487) (leaf 491)
def b95_96 := join (leaf 499) (leaf 503)
def b93_96 := join b93_94 b95_96
def b89_96 := join b89_92 b93_96
def b81_96 := join b81_88 b89_96
def b65_96 := join b65_80 b81_96
def b97_98 := join (leaf 509) (leaf 521)
def b99_100 := join (leaf 523) (leaf 541)
def b97_100 := join b97_98 b99_100
def b101_102 := join (leaf 547) (leaf 557)
def b103_104 := join (leaf 563) (leaf 569)
def b101_104 := join b101_102 b103_104
def b97_104 := join b97_100 b101_104
def b105_106 := join (leaf 571) (leaf 577)
def b107_108 := join (leaf 587) (leaf 593)
def b105_108 := join b105_106 b107_108
def b109_110 := join (leaf 599) (leaf 601)
def b111_112 := join (leaf 607) (leaf 613)
def b109_112 := join b109_110 b111_112
def b105_112 := join b105_108 b109_112
def b97_112 := join b97_104 b105_112
def b113_114 := join (leaf 617) (leaf 619)
def b115_116 := join (leaf 631) (leaf 641)
def b113_116 := join b113_114 b115_116
def b117_118 := join (leaf 643) (leaf 647)
def b119_120 := join (leaf 653) (leaf 659)
def b117_120 := join b117_118 b119_120
def b113_120 := join b113_116 b117_120
def b121_122 := join (leaf 661) (leaf 673)
def b123_124 := join (leaf 677) (leaf 683)
def b121_124 := join b121_122 b123_124
def b125_126 := join (leaf 691) (leaf 701)
def b127_128 := join (leaf 709) (leaf 719)
def b125_128 := join b125_126 b127_128
def b121_128 := join b121_124 b125_128
def b113_128 := join b113_120 b121_128
def b97_128 := join b97_112 b113_128
def b65_128 := join b65_96 b97_128
def b1_128 := join b1_64 b65_128
def b129_130 := join (leaf 727) (leaf 733)
def b131_132 := join (leaf 739) (leaf 743)
def b129_132 := join b129_130 b131_132
def b133_134 := join (leaf 751) (leaf 757)
def b135_136 := join (leaf 761) (leaf 769)
def b133_136 := join b133_134 b135_136
def b129_136 := join b129_132 b133_136
def b137_138 := join (leaf 773) (leaf 787)
def b139_140 := join (leaf 797) (leaf 809)
def b137_140 := join b137_138 b139_140
def b141_142 := join (leaf 811) (leaf 821)
def b143_144 := join (leaf 823) (leaf 827)
def b141_144 := join b141_142 b143_144
def b137_144 := join b137_140 b141_144
def b129_144 := join b129_136 b137_144
def b145_146 := join (leaf 829) (leaf 839)
def b147_148 := join (leaf 853) (leaf 857)
def b145_148 := join b145_146 b147_148
def b149_150 := join (leaf 859) (leaf 863)
def b151_152 := join (leaf 877) (leaf 881)
def b149_152 := join b149_150 b151_152
def b145_152 := join b145_148 b149_152
def b153_154 := join (leaf 883) (leaf 887)
def b155_156 := join (leaf 907) (leaf 911)
def b153_156 := join b153_154 b155_156
def b157_158 := join (leaf 919) (leaf 929)
def b159_160 := join (leaf 937) (leaf 941)
def b157_160 := join b157_158 b159_160
def b153_160 := join b153_156 b157_160
def b145_160 := join b145_152 b153_160
def b129_160 := join b129_144 b145_160
def b161_162 := join (leaf 947) (leaf 953)
def b163_164 := join (leaf 967) (leaf 971)
def b161_164 := join b161_162 b163_164
def b165_166 := join (leaf 977) (leaf 983)
def b167_168 := join (leaf 991) (leaf 997)
def b165_168 := join b165_166 b167_168
def b161_168 := join b161_164 b165_168
def b169_170 := join (leaf 1009) (leaf 1013)
def b171_172 := join (leaf 1019) (leaf 1021)
def b169_172 := join b169_170 b171_172
def b173_174 := join (leaf 1031) (leaf 1033)
def b175_176 := join (leaf 1039) (leaf 1049)
def b173_176 := join b173_174 b175_176
def b169_176 := join b169_172 b173_176
def b161_176 := join b161_168 b169_176
def b177_178 := join (leaf 1051) (leaf 1061)
def b179_180 := join (leaf 1063) (leaf 1069)
def b177_180 := join b177_178 b179_180
def b181_182 := join (leaf 1087) (leaf 1091)
def b183_184 := join (leaf 1093) (leaf 1097)
def b181_184 := join b181_182 b183_184
def b177_184 := join b177_180 b181_184
def b185_186 := join (leaf 1103) (leaf 1109)
def b187_188 := join (leaf 1117) (leaf 1123)
def b185_188 := join b185_186 b187_188
def b189_190 := join (leaf 1129) (leaf 1151)
def b191_192 := join (leaf 1153) (leaf 1163)
def b189_192 := join b189_190 b191_192
def b185_192 := join b185_188 b189_192
def b177_192 := join b177_184 b185_192
def b161_192 := join b161_176 b177_192
def b129_192 := join b129_160 b161_192
def b193_194 := join (leaf 1171) (leaf 1181)
def b195_196 := join (leaf 1187) (leaf 1193)
def b193_196 := join b193_194 b195_196
def b197_198 := join (leaf 1201) (leaf 1213)
def b199_200 := join (leaf 1217) (leaf 1223)
def b197_200 := join b197_198 b199_200
def b193_200 := join b193_196 b197_200
def b201_202 := join (leaf 1229) (leaf 1231)
def b203_204 := join (leaf 1237) (leaf 1249)
def b201_204 := join b201_202 b203_204
def b205_206 := join (leaf 1259) (leaf 1277)
def b207_208 := join (leaf 1279) (leaf 1283)
def b205_208 := join b205_206 b207_208
def b201_208 := join b201_204 b205_208
def b193_208 := join b193_200 b201_208
def b209_210 := join (leaf 1289) (leaf 1291)
def b211_212 := join (leaf 1297) (leaf 1301)
def b209_212 := join b209_210 b211_212
def b213_214 := join (leaf 1303) (leaf 1307)
def b215_216 := join (leaf 1319) (leaf 1321)
def b213_216 := join b213_214 b215_216
def b209_216 := join b209_212 b213_216
def b217_218 := join (leaf 1327) (leaf 1361)
def b219_220 := join (leaf 1367) (leaf 1373)
def b217_220 := join b217_218 b219_220
def b221_222 := join (leaf 1381) (leaf 1399)
def b223_224 := join (leaf 1409) (leaf 1423)
def b221_224 := join b221_222 b223_224
def b217_224 := join b217_220 b221_224
def b209_224 := join b209_216 b217_224
def b193_224 := join b193_208 b209_224
def b225_226 := join (leaf 1427) (leaf 1429)
def b227_228 := join (leaf 1433) (leaf 1439)
def b225_228 := join b225_226 b227_228
def b229_230 := join (leaf 1447) (leaf 1451)
def b231_232 := join (leaf 1453) (leaf 1459)
def b229_232 := join b229_230 b231_232
def b225_232 := join b225_228 b229_232
def b233_234 := join (leaf 1471) (leaf 1481)
def b235_236 := join (leaf 1483) (leaf 1487)
def b233_236 := join b233_234 b235_236
def b237_238 := join (leaf 1489) (leaf 1493)
def b239_240 := join (leaf 1499) (leaf 1511)
def b237_240 := join b237_238 b239_240
def b233_240 := join b233_236 b237_240
def b225_240 := join b225_232 b233_240
def b241_242 := join (leaf 1523) (leaf 1531)
def b243_244 := join (leaf 1543) (leaf 1549)
def b241_244 := join b241_242 b243_244
def b245_246 := join (leaf 1553) (leaf 1559)
def b247_248 := join (leaf 1567) (leaf 1571)
def b245_248 := join b245_246 b247_248
def b241_248 := join b241_244 b245_248
def b249_250 := join (leaf 1579) (leaf 1583)
def b251_252 := join (leaf 1597) (leaf 1601)
def b249_252 := join b249_250 b251_252
def b253_254 := join (leaf 1607) (leaf 1609)
def b255_256 := join (leaf 1613) (leaf 1619)
def b253_256 := join b253_254 b255_256
def b249_256 := join b249_252 b253_256
def b241_256 := join b241_248 b249_256
def b225_256 := join b225_240 b241_256
def b193_256 := join b193_224 b225_256
def b129_256 := join b129_192 b193_256
def b1_256 := join b1_128 b129_256
def b257_258 := join (leaf 1621) (leaf 1627)
def b259_260 := join (leaf 1637) (leaf 1657)
def b257_260 := join b257_258 b259_260
def b261_262 := join (leaf 1663) (leaf 1667)
def b263_264 := join (leaf 1669) (leaf 1693)
def b261_264 := join b261_262 b263_264
def b257_264 := join b257_260 b261_264
def b265_266 := join (leaf 1697) (leaf 1699)
def b267_268 := join (leaf 1709) (leaf 1721)
def b265_268 := join b265_266 b267_268
def b269_270 := join (leaf 1723) (leaf 1733)
def b271_272 := join (leaf 1741) (leaf 1747)
def b269_272 := join b269_270 b271_272
def b265_272 := join b265_268 b269_272
def b257_272 := join b257_264 b265_272
def b273_274 := join (leaf 1753) (leaf 1759)
def b275_276 := join (leaf 1777) (leaf 1783)
def b273_276 := join b273_274 b275_276
def b277_278 := join (leaf 1787) (leaf 1789)
def b279_280 := join (leaf 1801) (leaf 1811)
def b277_280 := join b277_278 b279_280
def b273_280 := join b273_276 b277_280
def b281_282 := join (leaf 1823) (leaf 1831)
def b283_284 := join (leaf 1847) (leaf 1861)
def b281_284 := join b281_282 b283_284
def b285_286 := join (leaf 1867) (leaf 1871)
def b287_288 := join (leaf 1873) (leaf 1877)
def b285_288 := join b285_286 b287_288
def b281_288 := join b281_284 b285_288
def b273_288 := join b273_280 b281_288
def b257_288 := join b257_272 b273_288
def b289_290 := join (leaf 1879) (leaf 1889)
def b291_292 := join (leaf 1901) (leaf 1907)
def b289_292 := join b289_290 b291_292
def b293_294 := join (leaf 1913) (leaf 1931)
def b295_296 := join (leaf 1933) (leaf 1949)
def b293_296 := join b293_294 b295_296
def b289_296 := join b289_292 b293_296
def b297_298 := join (leaf 1951) (leaf 1973)
def b299_300 := join (leaf 1979) (leaf 1987)
def b297_300 := join b297_298 b299_300
def b301_302 := join (leaf 1993) (leaf 1997)
def b303_304 := join (leaf 1999) (leaf 2003)
def b301_304 := join b301_302 b303_304
def b297_304 := join b297_300 b301_304
def b289_304 := join b289_296 b297_304
def b305_306 := join (leaf 2011) (leaf 2017)
def b307_308 := join (leaf 2027) (leaf 2029)
def b305_308 := join b305_306 b307_308
def b309_310 := join (leaf 2039) (leaf 2053)
def b311_312 := join (leaf 2063) (leaf 2069)
def b309_312 := join b309_310 b311_312
def b305_312 := join b305_308 b309_312
def b313_314 := join (leaf 2081) (leaf 2083)
def b315_316 := join (leaf 2087) (leaf 2089)
def b313_316 := join b313_314 b315_316
def b317_318 := join (leaf 2099) (leaf 2111)
def b319_320 := join (leaf 2113) (leaf 2129)
def b317_320 := join b317_318 b319_320
def b313_320 := join b313_316 b317_320
def b305_320 := join b305_312 b313_320
def b289_320 := join b289_304 b305_320
def b257_320 := join b257_288 b289_320
def b321_322 := join (leaf 2131) (leaf 2137)
def b323_324 := join (leaf 2141) (leaf 2143)
def b321_324 := join b321_322 b323_324
def b325_326 := join (leaf 2153) (leaf 2161)
def b327_328 := join (leaf 2179) (leaf 2203)
def b325_328 := join b325_326 b327_328
def b321_328 := join b321_324 b325_328
def b329_330 := join (leaf 2207) (leaf 2213)
def b331_332 := join (leaf 2221) (leaf 2237)
def b329_332 := join b329_330 b331_332
def b333_334 := join (leaf 2239) (leaf 2243)
def b335_336 := join (leaf 2251) (leaf 2267)
def b333_336 := join b333_334 b335_336
def b329_336 := join b329_332 b333_336
def b321_336 := join b321_328 b329_336
def b337_338 := join (leaf 2269) (leaf 2273)
def b339_340 := join (leaf 2281) (leaf 2287)
def b337_340 := join b337_338 b339_340
def b341_342 := join (leaf 2293) (leaf 2297)
def b343_344 := join (leaf 2309) (leaf 2311)
def b341_344 := join b341_342 b343_344
def b337_344 := join b337_340 b341_344
def b345_346 := join (leaf 2333) (leaf 2339)
def b347_348 := join (leaf 2341) (leaf 2347)
def b345_348 := join b345_346 b347_348
def b349_350 := join (leaf 2351) (leaf 2357)
def b351_352 := join (leaf 2371) (leaf 2377)
def b349_352 := join b349_350 b351_352
def b345_352 := join b345_348 b349_352
def b337_352 := join b337_344 b345_352
def b321_352 := join b321_336 b337_352
def b353_354 := join (leaf 2381) (leaf 2383)
def b355_356 := join (leaf 2389) (leaf 2393)
def b353_356 := join b353_354 b355_356
def b357_358 := join (leaf 2399) (leaf 2411)
def b359_360 := join (leaf 2417) (leaf 2423)
def b357_360 := join b357_358 b359_360
def b353_360 := join b353_356 b357_360
def b361_362 := join (leaf 2437) (leaf 2441)
def b363_364 := join (leaf 2447) (leaf 2459)
def b361_364 := join b361_362 b363_364
def b365_366 := join (leaf 2467) (leaf 2473)
def b367_368 := join (leaf 2477) (leaf 2503)
def b365_368 := join b365_366 b367_368
def b361_368 := join b361_364 b365_368
def b353_368 := join b353_360 b361_368
def b369_370 := join (leaf 2521) (leaf 2531)
def b371_372 := join (leaf 2539) (leaf 2543)
def b369_372 := join b369_370 b371_372
def b373_374 := join (leaf 2549) (leaf 2551)
def b375_376 := join (leaf 2557) (leaf 2579)
def b373_376 := join b373_374 b375_376
def b369_376 := join b369_372 b373_376
def b377_378 := join (leaf 2591) (leaf 2593)
def b379_380 := join (leaf 2609) (leaf 2617)
def b377_380 := join b377_378 b379_380
def b381_382 := join (leaf 2621) (leaf 2633)
def b383_384 := join (leaf 2647) (leaf 2657)
def b381_384 := join b381_382 b383_384
def b377_384 := join b377_380 b381_384
def b369_384 := join b369_376 b377_384
def b353_384 := join b353_368 b369_384
def b321_384 := join b321_352 b353_384
def b257_384 := join b257_320 b321_384
def b385_386 := join (leaf 2659) (leaf 2663)
def b387_388 := join (leaf 2671) (leaf 2677)
def b385_388 := join b385_386 b387_388
def b389_390 := join (leaf 2683) (leaf 2687)
def b391_392 := join (leaf 2689) (leaf 2693)
def b389_392 := join b389_390 b391_392
def b385_392 := join b385_388 b389_392
def b393_394 := join (leaf 2699) (leaf 2707)
def b395_396 := join (leaf 2711) (leaf 2713)
def b393_396 := join b393_394 b395_396
def b397_398 := join (leaf 2719) (leaf 2729)
def b399_400 := join (leaf 2731) (leaf 2741)
def b397_400 := join b397_398 b399_400
def b393_400 := join b393_396 b397_400
def b385_400 := join b385_392 b393_400
def b401_402 := join (leaf 2749) (leaf 2753)
def b403_404 := join (leaf 2767) (leaf 2777)
def b401_404 := join b401_402 b403_404
def b405_406 := join (leaf 2789) (leaf 2791)
def b407_408 := join (leaf 2797) (leaf 2801)
def b405_408 := join b405_406 b407_408
def b401_408 := join b401_404 b405_408
def b409_410 := join (leaf 2803) (leaf 2819)
def b411_412 := join (leaf 2833) (leaf 2837)
def b409_412 := join b409_410 b411_412
def b413_414 := join (leaf 2843) (leaf 2851)
def b415_416 := join (leaf 2857) (leaf 2861)
def b413_416 := join b413_414 b415_416
def b409_416 := join b409_412 b413_416
def b401_416 := join b401_408 b409_416
def b385_416 := join b385_400 b401_416
def b417_418 := join (leaf 2879) (leaf 2887)
def b419_420 := join (leaf 2897) (leaf 2903)
def b417_420 := join b417_418 b419_420
def b421_422 := join (leaf 2909) (leaf 2917)
def b423_424 := join (leaf 2927) (leaf 2939)
def b421_424 := join b421_422 b423_424
def b417_424 := join b417_420 b421_424
def b425_426 := join (leaf 2953) (leaf 2957)
def b427_428 := join (leaf 2963) (leaf 2969)
def b425_428 := join b425_426 b427_428
def b429_430 := join (leaf 2971) (leaf 2999)
def b431_432 := join (leaf 3001) (leaf 3011)
def b429_432 := join b429_430 b431_432
def b425_432 := join b425_428 b429_432
def b417_432 := join b417_424 b425_432
def b433_434 := join (leaf 3019) (leaf 3023)
def b435_436 := join (leaf 3037) (leaf 3041)
def b433_436 := join b433_434 b435_436
def b437_438 := join (leaf 3049) (leaf 3061)
def b439_440 := join (leaf 3067) (leaf 3079)
def b437_440 := join b437_438 b439_440
def b433_440 := join b433_436 b437_440
def b441_442 := join (leaf 3083) (leaf 3089)
def b443_444 := join (leaf 3109) (leaf 3119)
def b441_444 := join b441_442 b443_444
def b445_446 := join (leaf 3121) (leaf 3137)
def b447_448 := join (leaf 3163) (leaf 3167)
def b445_448 := join b445_446 b447_448
def b441_448 := join b441_444 b445_448
def b433_448 := join b433_440 b441_448
def b417_448 := join b417_432 b433_448
def b385_448 := join b385_416 b417_448
def b449_450 := join (leaf 3169) (leaf 3181)
def b451_452 := join (leaf 3187) (leaf 3191)
def b449_452 := join b449_450 b451_452
def b453_454 := join (leaf 3203) (leaf 3209)
def b455_456 := join (leaf 3217) (leaf 3221)
def b453_456 := join b453_454 b455_456
def b449_456 := join b449_452 b453_456
def b457_458 := join (leaf 3229) (leaf 3251)
def b459_460 := join (leaf 3253) (leaf 3257)
def b457_460 := join b457_458 b459_460
def b461_462 := join (leaf 3259) (leaf 3271)
def b463_464 := join (leaf 3299) (leaf 3301)
def b461_464 := join b461_462 b463_464
def b457_464 := join b457_460 b461_464
def b449_464 := join b449_456 b457_464
def b465_466 := join (leaf 3307) (leaf 3313)
def b467_468 := join (leaf 3319) (leaf 3323)
def b465_468 := join b465_466 b467_468
def b469_470 := join (leaf 3329) (leaf 3331)
def b471_472 := join (leaf 3343) (leaf 3347)
def b469_472 := join b469_470 b471_472
def b465_472 := join b465_468 b469_472
def b473_474 := join (leaf 3359) (leaf 3361)
def b475_476 := join (leaf 3371) (leaf 3373)
def b473_476 := join b473_474 b475_476
def b477_478 := join (leaf 3389) (leaf 3391)
def b479_480 := join (leaf 3407) (leaf 3413)
def b477_480 := join b477_478 b479_480
def b473_480 := join b473_476 b477_480
def b465_480 := join b465_472 b473_480
def b449_480 := join b449_464 b465_480
def b481_482 := join (leaf 3433) (leaf 3449)
def b483_484 := join (leaf 3457) (leaf 3461)
def b481_484 := join b481_482 b483_484
def b485_486 := join (leaf 3463) (leaf 3467)
def b487_488 := join (leaf 3469) (leaf 3491)
def b485_488 := join b485_486 b487_488
def b481_488 := join b481_484 b485_488
def b489_490 := join (leaf 3499) (leaf 3511)
def b491_492 := join (leaf 3517) (leaf 3527)
def b489_492 := join b489_490 b491_492
def b493_494 := join (leaf 3529) (leaf 3533)
def b495_496 := join (leaf 3539) (leaf 3541)
def b493_496 := join b493_494 b495_496
def b489_496 := join b489_492 b493_496
def b481_496 := join b481_488 b489_496
def b497_498 := join (leaf 3547) (leaf 3557)
def b499_500 := join (leaf 3559) (leaf 3571)
def b497_500 := join b497_498 b499_500
def b501_502 := join (leaf 3581) (leaf 3583)
def b503_504 := join (leaf 3593) (leaf 3607)
def b501_504 := join b501_502 b503_504
def b497_504 := join b497_500 b501_504
def b505_506 := join (leaf 3613) (leaf 3617)
def b507_508 := join (leaf 3623) (leaf 3631)
def b505_508 := join b505_506 b507_508
def b509_510 := join (leaf 3637) (leaf 3643)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c4 : Goal 4 :=
  certify 4 (join b1_2 (join (leaf 5) (leaf 7))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c5 : Goal 5 :=
  certify 5 (join b1_4 (leaf 11)) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c6 : Goal 6 :=
  certify 6 (join b1_4 (join (leaf 11) (leaf 19))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c7 : Goal 7 :=
  certify 7 (join b1_4 (join b5_6 (leaf 29))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c8 : Goal 8 :=
  certify 8 (join b1_4 (join b5_6 (join (leaf 17) (leaf 29)))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c9 : Goal 9 :=
  certify 9 (join b1_8 (leaf 31)) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c10 : Goal 10 :=
  certify 10 (join b1_8 (join (leaf 23) (leaf 31))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c11 : Goal 11 :=
  certify 11 (join b1_8 (join b9_10 (leaf 31))) 34 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c12 : Goal 12 :=
  certify 12 (join b1_8 (join b9_10 (join (leaf 31) (leaf 61)))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c13 : Goal 13 :=
  certify 13 (join b1_8 (join b9_12 (leaf 59))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c14 : Goal 14 :=
  certify 14 (join b1_8 (join b9_12 (join (leaf 41) (leaf 71)))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c15 : Goal 15 :=
  certify 15 (join b1_8 (join b9_12 (join b13_14 (leaf 53)))) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c16 : Goal 16 :=
  certify 16 (join b1_8 (join b9_12 (join b13_14 (join (leaf 47) (leaf 61))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c17 : Goal 17 :=
  certify 17 (join b1_16 (leaf 149)) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c18 : Goal 18 :=
  certify 18 (join b1_16 (join (leaf 59) (leaf 109))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c19 : Goal 19 :=
  certify 19 (join b1_16 (join b17_18 (leaf 101))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c20 : Goal 20 :=
  certify 20 (join b1_16 (join b17_18 (join (leaf 67) (leaf 197)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c21 : Goal 21 :=
  certify 21 (join b1_16 (join b17_20 (leaf 113))) 22 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c22 : Goal 22 :=
  certify 22 (join b1_16 (join b17_20 (join (leaf 73) (leaf 113)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c23 : Goal 23 :=
  certify 23 (join b1_16 (join b17_20 (join b21_22 (leaf 139)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c24 : Goal 24 :=
  certify 24 (join b1_16 (join b17_20 (join b21_22 (join (leaf 83) (leaf 179))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c25 : Goal 25 :=
  certify 25 (join b1_16 (join b17_24 (leaf 131))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c26 : Goal 26 :=
  certify 26 (join b1_16 (join b17_24 (join (leaf 97) (leaf 233)))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c27 : Goal 27 :=
  certify 27 (join b1_16 (join b17_24 (join b25_26 (leaf 127)))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c28 : Goal 28 :=
  certify 28 (join b1_16 (join b17_24 (join b25_26 (join (leaf 103) (leaf 137))))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c29 : Goal 29 :=
  certify 29 (join b1_16 (join b17_24 (join b25_28 (leaf 113)))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c30 : Goal 30 :=
  certify 30 (join b1_16 (join b17_24 (join b25_28 (join (leaf 109) (leaf 191))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c31 : Goal 31 :=
  certify 31 (join b1_16 (join b17_24 (join b25_28 (join b29_30 (leaf 223))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c32 : Goal 32 :=
  certify 32 (join b1_16 (join b17_24 (join b25_28 (join b29_30 (join (leaf 127) (leaf 191)))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c33 : Goal 33 :=
  certify 33 (join b1_32 (leaf 151)) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c34 : Goal 34 :=
  certify 34 (join b1_32 (join (leaf 137) (leaf 241))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c35 : Goal 35 :=
  certify 35 (join b1_32 (join b33_34 (leaf 311))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c36 : Goal 36 :=
  certify 36 (join b1_32 (join b33_34 (join (leaf 149) (leaf 167)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c37 : Goal 37 :=
  certify 37 (join b1_32 (join b33_36 (leaf 199))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c38 : Goal 38 :=
  certify 38 (join b1_32 (join b33_36 (join (leaf 157) (leaf 167)))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c39 : Goal 39 :=
  certify 39 (join b1_32 (join b33_36 (join b37_38 (leaf 191)))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c40 : Goal 40 :=
  certify 40 (join b1_32 (join b33_36 (join b37_38 (join (leaf 167) (leaf 401))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c41 : Goal 41 :=
  certify 41 (join b1_32 (join b33_40 (leaf 227))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c42 : Goal 42 :=
  certify 42 (join b1_32 (join b33_40 (join (leaf 179) (leaf 277)))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c43 : Goal 43 :=
  certify 43 (join b1_32 (join b33_40 (join b41_42 (leaf 197)))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c44 : Goal 44 :=
  certify 44 (join b1_32 (join b33_40 (join b41_42 (join (leaf 191) (leaf 257))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c45 : Goal 45 :=
  certify 45 (join b1_32 (join b33_40 (join b41_44 (leaf 263)))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c46 : Goal 46 :=
  certify 46 (join b1_32 (join b33_40 (join b41_44 (join (leaf 197) (leaf 233))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c47 : Goal 47 :=
  certify 47 (join b1_32 (join b33_40 (join b41_44 (join b45_46 (leaf 277))))) 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c48 : Goal 48 :=
  certify 48 (join b1_32 (join b33_40 (join b41_44 (join b45_46 (join (leaf 211) (leaf 389)))))) 39 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c49 : Goal 49 :=
  certify 49 (join b1_32 (join b33_48 (leaf 251))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c50 : Goal 50 :=
  certify 50 (join b1_32 (join b33_48 (join (leaf 227) (leaf 263)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c51 : Goal 51 :=
  certify 51 (join b1_32 (join b33_48 (join b49_50 (leaf 373)))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c52 : Goal 52 :=
  certify 52 (join b1_32 (join b33_48 (join b49_50 (join (leaf 233) (leaf 499))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c53 : Goal 53 :=
  certify 53 (join b1_32 (join b33_48 (join b49_52 (leaf 503)))) 28 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c54 : Goal 54 :=
  certify 54 (join b1_32 (join b33_48 (join b49_52 (join (leaf 241) (leaf 311))))) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c55 : Goal 55 :=
  certify 55 (join b1_32 (join b33_48 (join b49_52 (join b53_54 (leaf 487))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c56 : Goal 56 :=
  certify 56 (join b1_32 (join b33_48 (join b49_52 (join b53_54 (join (leaf 257) (leaf 433)))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c57 : Goal 57 :=
  certify 57 (join b1_32 (join b33_48 (join b49_56 (leaf 283)))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c58 : Goal 58 :=
  certify 58 (join b1_32 (join b33_48 (join b49_56 (join (leaf 269) (leaf 281))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c59 : Goal 59 :=
  certify 59 (join b1_32 (join b33_48 (join b49_56 (join b57_58 (leaf 587))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c60 : Goal 60 :=
  certify 60 (join b1_32 (join b33_48 (join b49_56 (join b57_58 (join (leaf 277) (leaf 457)))))) 28 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c61 : Goal 61 :=
  certify 61 (join b1_32 (join b33_48 (join b49_56 (join b57_60 (leaf 739))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c62 : Goal 62 :=
  certify 62 (join b1_32 (join b33_48 (join b49_56 (join b57_60 (join (leaf 283) (leaf 373)))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c63 : Goal 63 :=
  certify 63 (join b1_32 (join b33_48 (join b49_56 (join b57_60 (join b61_62 (leaf 313)))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c64 : Goal 64 :=
  certify 64 (join b1_32 (join b33_48 (join b49_56 (join b57_60 (join b61_62 (join (leaf 307) (leaf 709))))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c65 : Goal 65 :=
  certify 65 (join b1_64 (leaf 797)) 34 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c66 : Goal 66 :=
  certify 66 (join b1_64 (join (leaf 313) (leaf 463))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c67 : Goal 67 :=
  certify 67 (join b1_64 (join b65_66 (leaf 353))) 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c68 : Goal 68 :=
  certify 68 (join b1_64 (join b65_66 (join (leaf 331) (leaf 389)))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c69 : Goal 69 :=
  certify 69 (join b1_64 (join b65_68 (leaf 449))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c70 : Goal 70 :=
  certify 70 (join b1_64 (join b65_68 (join (leaf 347) (leaf 509)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c71 : Goal 71 :=
  certify 71 (join b1_64 (join b65_68 (join b69_70 (leaf 379)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c72 : Goal 72 :=
  certify 72 (join b1_64 (join b65_68 (join b69_70 (join (leaf 353) (leaf 541))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c73 : Goal 73 :=
  certify 73 (join b1_64 (join b65_72 (leaf 983))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c74 : Goal 74 :=
  certify 74 (join b1_64 (join b65_72 (join (leaf 367) (leaf 379)))) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c75 : Goal 75 :=
  certify 75 (join b1_64 (join b65_72 (join b73_74 (leaf 379)))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c76 : Goal 76 :=
  certify 76 (join b1_64 (join b65_72 (join b73_74 (join (leaf 379) (leaf 647))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c77 : Goal 77 :=
  certify 77 (join b1_64 (join b65_72 (join b73_76 (leaf 853)))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c78 : Goal 78 :=
  certify 78 (join b1_64 (join b65_72 (join b73_76 (join (leaf 389) (leaf 479))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c79 : Goal 79 :=
  certify 79 (join b1_64 (join b65_72 (join b73_76 (join b77_78 (leaf 631))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c80 : Goal 80 :=
  certify 80 (join b1_64 (join b65_72 (join b73_76 (join b77_78 (join (leaf 401) (leaf 461)))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c81 : Goal 81 :=
  certify 81 (join b1_64 (join b65_80 (leaf 691))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c82 : Goal 82 :=
  certify 82 (join b1_64 (join b65_80 (join (leaf 419) (leaf 647)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c83 : Goal 83 :=
  certify 83 (join b1_64 (join b65_80 (join b81_82 (leaf 653)))) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c84 : Goal 84 :=
  certify 84 (join b1_64 (join b65_80 (join b81_82 (join (leaf 431) (leaf 449))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c85 : Goal 85 :=
  certify 85 (join b1_64 (join b65_80 (join b81_84 (leaf 607)))) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c86 : Goal 86 :=
  certify 86 (join b1_64 (join b65_80 (join b81_84 (join (leaf 439) (leaf 751))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c87 : Goal 87 :=
  certify 87 (join b1_64 (join b65_80 (join b81_84 (join b85_86 (leaf 461))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c88 : Goal 88 :=
  certify 88 (join b1_64 (join b65_80 (join b81_84 (join b85_86 (join (leaf 449) (leaf 463)))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c89 : Goal 89 :=
  certify 89 (join b1_64 (join b65_80 (join b81_88 (leaf 491)))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c90 : Goal 90 :=
  certify 90 (join b1_64 (join b65_80 (join b81_88 (join (leaf 461) (leaf 523))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c91 : Goal 91 :=
  certify 91 (join b1_64 (join b65_80 (join b81_88 (join b89_90 (leaf 617))))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c92 : Goal 92 :=
  certify 92 (join b1_64 (join b65_80 (join b81_88 (join b89_90 (join (leaf 467) (leaf 509)))))) 23 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c93 : Goal 93 :=
  certify 93 (join b1_64 (join b65_80 (join b81_88 (join b89_92 (leaf 691))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c94 : Goal 94 :=
  certify 94 (join b1_64 (join b65_80 (join b81_88 (join b89_92 (join (leaf 487) (leaf 691)))))) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c95 : Goal 95 :=
  certify 95 (join b1_64 (join b65_80 (join b81_88 (join b89_92 (join b93_94 (leaf 509)))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c96 : Goal 96 :=
  certify 96 (join b1_64 (join b65_80 (join b81_88 (join b89_92 (join b93_94 (join (leaf 499) (leaf 521))))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c97 : Goal 97 :=
  certify 97 (join b1_64 (join b65_96 (leaf 941))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c98 : Goal 98 :=
  certify 98 (join b1_64 (join b65_96 (join (leaf 509) (leaf 673)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c99 : Goal 99 :=
  certify 99 (join b1_64 (join b65_96 (join b97_98 (leaf 827)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c100 : Goal 100 :=
  certify 100 (join b1_64 (join b65_96 (join b97_98 (join (leaf 523) (leaf 743))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c101 : Goal 101 :=
  certify 101 (join b1_64 (join b65_96 (join b97_100 (leaf 577)))) 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c102 : Goal 102 :=
  certify 102 (join b1_64 (join b65_96 (join b97_100 (join (leaf 547) (leaf 571))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c103 : Goal 103 :=
  certify 103 (join b1_64 (join b65_96 (join b97_100 (join b101_102 (leaf 691))))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c104 : Goal 104 :=
  certify 104 (join b1_64 (join b65_96 (join b97_100 (join b101_102 (join (leaf 563) (leaf 643)))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c105 : Goal 105 :=
  certify 105 (join b1_64 (join b65_96 (join b97_104 (leaf 1049)))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c106 : Goal 106 :=
  certify 106 (join b1_64 (join b65_96 (join b97_104 (join (leaf 571) (leaf 1187))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c107 : Goal 107 :=
  certify 107 (join b1_64 (join b65_96 (join b97_104 (join b105_106 (leaf 677))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c108 : Goal 108 :=
  certify 108 (join b1_64 (join b65_96 (join b97_104 (join b105_106 (join (leaf 587) (leaf 911)))))) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c109 : Goal 109 :=
  certify 109 (join b1_64 (join b65_96 (join b97_104 (join b105_108 (leaf 683))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c110 : Goal 110 :=
  certify 110 (join b1_64 (join b65_96 (join b97_104 (join b105_108 (join (leaf 599) (leaf 1367)))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c111 : Goal 111 :=
  certify 111 (join b1_64 (join b65_96 (join b97_104 (join b105_108 (join b109_110 (leaf 797)))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c112 : Goal 112 :=
  certify 112 (join b1_64 (join b65_96 (join b97_104 (join b105_108 (join b109_110 (join (leaf 607) (leaf 709))))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c113 : Goal 113 :=
  certify 113 (join b1_64 (join b65_96 (join b97_112 (leaf 859)))) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c114 : Goal 114 :=
  certify 114 (join b1_64 (join b65_96 (join b97_112 (join (leaf 617) (leaf 683))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c115 : Goal 115 :=
  certify 115 (join b1_64 (join b65_96 (join b97_112 (join b113_114 (leaf 719))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c116 : Goal 116 :=
  certify 116 (join b1_64 (join b65_96 (join b97_112 (join b113_114 (join (leaf 631) (leaf 719)))))) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c117 : Goal 117 :=
  certify 117 (join b1_64 (join b65_96 (join b97_112 (join b113_116 (leaf 1181))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c118 : Goal 118 :=
  certify 118 (join b1_64 (join b65_96 (join b97_112 (join b113_116 (join (leaf 643) (leaf 1021)))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c119 : Goal 119 :=
  certify 119 (join b1_64 (join b65_96 (join b97_112 (join b113_116 (join b117_118 (leaf 1583)))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c120 : Goal 120 :=
  certify 120 (join b1_64 (join b65_96 (join b97_112 (join b113_116 (join b117_118 (join (leaf 653) (leaf 1249))))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c121 : Goal 121 :=
  certify 121 (join b1_64 (join b65_96 (join b97_112 (join b113_120 (leaf 881))))) 39 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c122 : Goal 122 :=
  certify 122 (join b1_64 (join b65_96 (join b97_112 (join b113_120 (join (leaf 661) (leaf 997)))))) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c123 : Goal 123 :=
  certify 123 (join b1_64 (join b65_96 (join b97_112 (join b113_120 (join b121_122 (leaf 997)))))) 38 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c124 : Goal 124 :=
  certify 124 (join b1_64 (join b65_96 (join b97_112 (join b113_120 (join b121_122 (join (leaf 677) (leaf 839))))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c125 : Goal 125 :=
  certify 125 (join b1_64 (join b65_96 (join b97_112 (join b113_120 (join b121_124 (leaf 743)))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c126 : Goal 126 :=
  certify 126 (join b1_64 (join b65_96 (join b97_112 (join b113_120 (join b121_124 (join (leaf 691) (leaf 929))))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c127 : Goal 127 :=
  certify 127 (join b1_64 (join b65_96 (join b97_112 (join b113_120 (join b121_124 (join b125_126 (leaf 1103))))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c128 : Goal 128 :=
  certify 128 (join b1_64 (join b65_96 (join b97_112 (join b113_120 (join b121_124 (join b125_126 (join (leaf 709) (leaf 1171)))))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c129 : Goal 129 :=
  certify 129 (join b1_128 (leaf 733)) 35 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c130 : Goal 130 :=
  certify 130 (join b1_128 (join (leaf 727) (leaf 883))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c131 : Goal 131 :=
  certify 131 (join b1_128 (join b129_130 (leaf 863))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c132 : Goal 132 :=
  certify 132 (join b1_128 (join b129_130 (join (leaf 739) (leaf 773)))) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c133 : Goal 133 :=
  certify 133 (join b1_128 (join b129_132 (leaf 1861))) 23 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c134 : Goal 134 :=
  certify 134 (join b1_128 (join b129_132 (join (leaf 751) (leaf 3089)))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c135 : Goal 135 :=
  certify 135 (join b1_128 (join b129_132 (join b133_134 (leaf 1051)))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c136 : Goal 136 :=
  certify 136 (join b1_128 (join b129_132 (join b133_134 (join (leaf 761) (leaf 2339))))) 59 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c137 : Goal 137 :=
  certify 137 (join b1_128 (join b129_136 (leaf 1601))) 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c138 : Goal 138 :=
  certify 138 (join b1_128 (join b129_136 (join (leaf 773) (leaf 809)))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c139 : Goal 139 :=
  certify 139 (join b1_128 (join b129_136 (join b137_138 (leaf 877)))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c140 : Goal 140 :=
  certify 140 (join b1_128 (join b129_136 (join b137_138 (join (leaf 797) (leaf 937))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c141 : Goal 141 :=
  certify 141 (join b1_128 (join b129_136 (join b137_140 (leaf 1667)))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c142 : Goal 142 :=
  certify 142 (join b1_128 (join b129_136 (join b137_140 (join (leaf 811) (leaf 863))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c143 : Goal 143 :=
  certify 143 (join b1_128 (join b129_136 (join b137_140 (join b141_142 (leaf 1061))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c144 : Goal 144 :=
  certify 144 (join b1_128 (join b129_136 (join b137_140 (join b141_142 (join (leaf 823) (leaf 1009)))))) 22 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c145 : Goal 145 :=
  certify 145 (join b1_128 (join b129_144 (leaf 1109))) 40 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c146 : Goal 146 :=
  certify 146 (join b1_128 (join b129_144 (join (leaf 829) (leaf 1153)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c147 : Goal 147 :=
  certify 147 (join b1_128 (join b129_144 (join b145_146 (leaf 1019)))) 34 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c148 : Goal 148 :=
  certify 148 (join b1_128 (join b129_144 (join b145_146 (join (leaf 853) (leaf 1609))))) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c149 : Goal 149 :=
  certify 149 (join b1_128 (join b129_144 (join b145_148 (leaf 1103)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c150 : Goal 150 :=
  certify 150 (join b1_128 (join b129_144 (join b145_148 (join (leaf 859) (leaf 1259))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c151 : Goal 151 :=
  certify 151 (join b1_128 (join b129_144 (join b145_148 (join b149_150 (leaf 2371))))) 51 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c152 : Goal 152 :=
  certify 152 (join b1_128 (join b129_144 (join b145_148 (join b149_150 (join (leaf 877) (leaf 2633)))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c153 : Goal 153 :=
  certify 153 (join b1_128 (join b129_144 (join b145_152 (leaf 907)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c154 : Goal 154 :=
  certify 154 (join b1_128 (join b129_144 (join b145_152 (join (leaf 883) (leaf 967))))) 70 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c155 : Goal 155 :=
  certify 155 (join b1_128 (join b129_144 (join b145_152 (join b153_154 (leaf 997))))) 38 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c156 : Goal 156 :=
  certify 156 (join b1_128 (join b129_144 (join b145_152 (join b153_154 (join (leaf 907) (leaf 1327)))))) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c157 : Goal 157 :=
  certify 157 (join b1_128 (join b129_144 (join b145_152 (join b153_156 (leaf 1009))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c158 : Goal 158 :=
  certify 158 (join b1_128 (join b129_144 (join b145_152 (join b153_156 (join (leaf 919) (leaf 1033)))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c159 : Goal 159 :=
  certify 159 (join b1_128 (join b129_144 (join b145_152 (join b153_156 (join b157_158 (leaf 2441)))))) 44 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c160 : Goal 160 :=
  certify 160 (join b1_128 (join b129_144 (join b145_152 (join b153_156 (join b157_158 (join (leaf 937) (leaf 1117))))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c161 : Goal 161 :=
  certify 161 (join b1_128 (join b129_160 (leaf 1033))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c162 : Goal 162 :=
  certify 162 (join b1_128 (join b129_160 (join (leaf 947) (leaf 1723)))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c163 : Goal 163 :=
  certify 163 (join b1_128 (join b129_160 (join b161_162 (leaf 1091)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c164 : Goal 164 :=
  certify 164 (join b1_128 (join b129_160 (join b161_162 (join (leaf 967) (leaf 1933))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c165 : Goal 165 :=
  certify 165 (join b1_128 (join b129_160 (join b161_164 (leaf 1663)))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c166 : Goal 166 :=
  certify 166 (join b1_128 (join b129_160 (join b161_164 (join (leaf 977) (leaf 1301))))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c167 : Goal 167 :=
  certify 167 (join b1_128 (join b129_160 (join b161_164 (join b165_166 (leaf 1223))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c168 : Goal 168 :=
  certify 168 (join b1_128 (join b129_160 (join b161_164 (join b165_166 (join (leaf 991) (leaf 1109)))))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c169 : Goal 169 :=
  certify 169 (join b1_128 (join b129_160 (join b161_168 (leaf 1709)))) 23 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c170 : Goal 170 :=
  certify 170 (join b1_128 (join b129_160 (join b161_168 (join (leaf 1009) (leaf 1193))))) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c171 : Goal 171 :=
  certify 171 (join b1_128 (join b129_160 (join b161_168 (join b169_170 (leaf 1019))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c172 : Goal 172 :=
  certify 172 (join b1_128 (join b129_160 (join b161_168 (join b169_170 (join (leaf 1019) (leaf 1021)))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c173 : Goal 173 :=
  certify 173 (join b1_128 (join b129_160 (join b161_168 (join b169_172 (leaf 1303))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c174 : Goal 174 :=
  certify 174 (join b1_128 (join b129_160 (join b161_168 (join b169_172 (join (leaf 1031) (leaf 1693)))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c175 : Goal 175 :=
  certify 175 (join b1_128 (join b129_160 (join b161_168 (join b169_172 (join b173_174 (leaf 1427)))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c176 : Goal 176 :=
  certify 176 (join b1_128 (join b129_160 (join b161_168 (join b169_172 (join b173_174 (join (leaf 1039) (leaf 1483))))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c177 : Goal 177 :=
  certify 177 (join b1_128 (join b129_160 (join b161_176 (leaf 1879)))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c178 : Goal 178 :=
  certify 178 (join b1_128 (join b129_160 (join b161_176 (join (leaf 1051) (leaf 1697))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c179 : Goal 179 :=
  certify 179 (join b1_128 (join b129_160 (join b161_176 (join b177_178 (leaf 1103))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c180 : Goal 180 :=
  certify 180 (join b1_128 (join b129_160 (join b161_176 (join b177_178 (join (leaf 1063) (leaf 1301)))))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c181 : Goal 181 :=
  certify 181 (join b1_128 (join b129_160 (join b161_176 (join b177_180 (leaf 1459))))) 22 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c182 : Goal 182 :=
  certify 182 (join b1_128 (join b129_160 (join b161_176 (join b177_180 (join (leaf 1087) (leaf 2347)))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c183 : Goal 183 :=
  certify 183 (join b1_128 (join b129_160 (join b161_176 (join b177_180 (join b181_182 (leaf 1657)))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c184 : Goal 184 :=
  certify 184 (join b1_128 (join b129_160 (join b161_176 (join b177_180 (join b181_182 (join (leaf 1093) (leaf 1307))))))) 60 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c185 : Goal 185 :=
  certify 185 (join b1_128 (join b129_160 (join b161_176 (join b177_184 (leaf 2063))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c186 : Goal 186 :=
  certify 186 (join b1_128 (join b129_160 (join b161_176 (join b177_184 (join (leaf 1103) (leaf 2221)))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c187 : Goal 187 :=
  certify 187 (join b1_128 (join b129_160 (join b161_176 (join b177_184 (join b185_186 (leaf 1307)))))) 44 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c188 : Goal 188 :=
  certify 188 (join b1_128 (join b129_160 (join b161_176 (join b177_184 (join b185_186 (join (leaf 1117) (leaf 1471))))))) 43 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c189 : Goal 189 :=
  certify 189 (join b1_128 (join b129_160 (join b161_176 (join b177_184 (join b185_188 (leaf 2687)))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c190 : Goal 190 :=
  certify 190 (join b1_128 (join b129_160 (join b161_176 (join b177_184 (join b185_188 (join (leaf 1129) (leaf 1367))))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c191 : Goal 191 :=
  certify 191 (join b1_128 (join b129_160 (join b161_176 (join b177_184 (join b185_188 (join b189_190 (leaf 2089))))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c192 : Goal 192 :=
  certify 192 (join b1_128 (join b129_160 (join b161_176 (join b177_184 (join b185_188 (join b189_190 (join (leaf 1153) (leaf 1543)))))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c193 : Goal 193 :=
  certify 193 (join b1_128 (join b129_192 (leaf 2039))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c194 : Goal 194 :=
  certify 194 (join b1_128 (join b129_192 (join (leaf 1171) (leaf 1549)))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c195 : Goal 195 :=
  certify 195 (join b1_128 (join b129_192 (join b193_194 (leaf 1697)))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c196 : Goal 196 :=
  certify 196 (join b1_128 (join b129_192 (join b193_194 (join (leaf 1187) (leaf 1993))))) 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c197 : Goal 197 :=
  certify 197 (join b1_128 (join b129_192 (join b193_196 (leaf 1483)))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c198 : Goal 198 :=
  certify 198 (join b1_128 (join b129_192 (join b193_196 (join (leaf 1201) (leaf 1433))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c199 : Goal 199 :=
  certify 199 (join b1_128 (join b129_192 (join b193_196 (join b197_198 (leaf 2131))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c200 : Goal 200 :=
  certify 200 (join b1_128 (join b129_192 (join b193_196 (join b197_198 (join (leaf 1217) (leaf 1571)))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c201 : Goal 201 :=
  certify 201 (join b1_128 (join b129_192 (join b193_200 (leaf 1627)))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c202 : Goal 202 :=
  certify 202 (join b1_128 (join b129_192 (join b193_200 (join (leaf 1229) (leaf 1307))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c203 : Goal 203 :=
  certify 203 (join b1_128 (join b129_192 (join b193_200 (join b201_202 (leaf 1553))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c204 : Goal 204 :=
  certify 204 (join b1_128 (join b129_192 (join b193_200 (join b201_202 (join (leaf 1237) (leaf 1877)))))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c205 : Goal 205 :=
  certify 205 (join b1_128 (join b129_192 (join b193_200 (join b201_204 (leaf 1423))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c206 : Goal 206 :=
  certify 206 (join b1_128 (join b129_192 (join b193_200 (join b201_204 (join (leaf 1259) (leaf 1499)))))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c207 : Goal 207 :=
  certify 207 (join b1_128 (join b129_192 (join b193_200 (join b201_204 (join b205_206 (leaf 1699)))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c208 : Goal 208 :=
  certify 208 (join b1_128 (join b129_192 (join b193_200 (join b201_204 (join b205_206 (join (leaf 1279) (leaf 2053))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c209 : Goal 209 :=
  certify 209 (join b1_128 (join b129_192 (join b193_208 (leaf 2063)))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c210 : Goal 210 :=
  certify 210 (join b1_128 (join b129_192 (join b193_208 (join (leaf 1289) (leaf 1303))))) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c211 : Goal 211 :=
  certify 211 (join b1_128 (join b129_192 (join b193_208 (join b209_210 (leaf 3079))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c212 : Goal 212 :=
  certify 212 (join b1_128 (join b129_192 (join b193_208 (join b209_210 (join (leaf 1297) (leaf 1451)))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c213 : Goal 213 :=
  certify 213 (join b1_128 (join b129_192 (join b193_208 (join b209_212 (leaf 2857))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c214 : Goal 214 :=
  certify 214 (join b1_128 (join b129_192 (join b193_208 (join b209_212 (join (leaf 1303) (leaf 1483)))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c215 : Goal 215 :=
  certify 215 (join b1_128 (join b129_192 (join b193_208 (join b209_212 (join b213_214 (leaf 1459)))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c216 : Goal 216 :=
  certify 216 (join b1_128 (join b129_192 (join b193_208 (join b209_212 (join b213_214 (join (leaf 1319) (leaf 1361))))))) 56 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c217 : Goal 217 :=
  certify 217 (join b1_128 (join b129_192 (join b193_208 (join b209_216 (leaf 1459))))) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c218 : Goal 218 :=
  certify 218 (join b1_128 (join b129_192 (join b193_208 (join b209_216 (join (leaf 1327) (leaf 4271)))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c219 : Goal 219 :=
  certify 219 (join b1_128 (join b129_192 (join b193_208 (join b209_216 (join b217_218 (leaf 3461)))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c220 : Goal 220 :=
  certify 220 (join b1_128 (join b129_192 (join b193_208 (join b209_216 (join b217_218 (join (leaf 1367) (leaf 4051))))))) 28 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c221 : Goal 221 :=
  certify 221 (join b1_128 (join b129_192 (join b193_208 (join b209_216 (join b217_220 (leaf 1627)))))) 35 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c222 : Goal 222 :=
  certify 222 (join b1_128 (join b129_192 (join b193_208 (join b209_216 (join b217_220 (join (leaf 1381) (leaf 1523))))))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c223 : Goal 223 :=
  certify 223 (join b1_128 (join b129_192 (join b193_208 (join b209_216 (join b217_220 (join b221_222 (leaf 1583))))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c224 : Goal 224 :=
  certify 224 (join b1_128 (join b129_192 (join b193_208 (join b209_216 (join b217_220 (join b221_222 (join (leaf 1409) (leaf 2281)))))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c225 : Goal 225 :=
  certify 225 (join b1_128 (join b129_192 (join b193_224 (leaf 3607)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c226 : Goal 226 :=
  certify 226 (join b1_128 (join b129_192 (join b193_224 (join (leaf 1427) (leaf 1753))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c227 : Goal 227 :=
  certify 227 (join b1_128 (join b129_192 (join b193_224 (join b225_226 (leaf 1523))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c228 : Goal 228 :=
  certify 228 (join b1_128 (join b129_192 (join b193_224 (join b225_226 (join (leaf 1433) (leaf 1553)))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c229 : Goal 229 :=
  certify 229 (join b1_128 (join b129_192 (join b193_224 (join b225_228 (leaf 1453))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c230 : Goal 230 :=
  certify 230 (join b1_128 (join b129_192 (join b193_224 (join b225_228 (join (leaf 1447) (leaf 3607)))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c231 : Goal 231 :=
  certify 231 (join b1_128 (join b129_192 (join b193_224 (join b225_228 (join b229_230 (leaf 1619)))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c232 : Goal 232 :=
  certify 232 (join b1_128 (join b129_192 (join b193_224 (join b225_228 (join b229_230 (join (leaf 1453) (leaf 2243))))))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c233 : Goal 233 :=
  certify 233 (join b1_128 (join b129_192 (join b193_224 (join b225_232 (leaf 4093))))) 47 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c234 : Goal 234 :=
  certify 234 (join b1_128 (join b129_192 (join b193_224 (join b225_232 (join (leaf 1471) (leaf 4007)))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c235 : Goal 235 :=
  certify 235 (join b1_128 (join b129_192 (join b193_224 (join b225_232 (join b233_234 (leaf 2459)))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c236 : Goal 236 :=
  certify 236 (join b1_128 (join b129_192 (join b193_224 (join b225_232 (join b233_234 (join (leaf 1483) (leaf 1511))))))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c237 : Goal 237 :=
  certify 237 (join b1_128 (join b129_192 (join b193_224 (join b225_232 (join b233_236 (leaf 1741)))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c238 : Goal 238 :=
  certify 238 (join b1_128 (join b129_192 (join b193_224 (join b225_232 (join b233_236 (join (leaf 1489) (leaf 2591))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c239 : Goal 239 :=
  certify 239 (join b1_128 (join b129_192 (join b193_224 (join b225_232 (join b233_236 (join b237_238 (leaf 2207))))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c240 : Goal 240 :=
  certify 240 (join b1_128 (join b129_192 (join b193_224 (join b225_232 (join b233_236 (join b237_238 (join (leaf 1499) (leaf 1613)))))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c241 : Goal 241 :=
  certify 241 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (leaf 2269))))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c242 : Goal 242 :=
  certify 242 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join (leaf 1523) (leaf 1993)))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c243 : Goal 243 :=
  certify 243 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_242 (leaf 1667)))))) 26 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c244 : Goal 244 :=
  certify 244 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_242 (join (leaf 1543) (leaf 2131))))))) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c245 : Goal 245 :=
  certify 245 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_244 (leaf 3259)))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c246 : Goal 246 :=
  certify 246 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_244 (join (leaf 1553) (leaf 1669))))))) 40 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c247 : Goal 247 :=
  certify 247 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_244 (join b245_246 (leaf 4691))))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c248 : Goal 248 :=
  certify 248 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_244 (join b245_246 (join (leaf 1567) (leaf 2237)))))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c249 : Goal 249 :=
  certify 249 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_248 (leaf 1913)))))) 22 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c250 : Goal 250 :=
  certify 250 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_248 (join (leaf 1579) (leaf 2789))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c251 : Goal 251 :=
  certify 251 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_248 (join b249_250 (leaf 1657))))))) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c252 : Goal 252 :=
  certify 252 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_248 (join b249_250 (join (leaf 1597) (leaf 1721)))))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c253 : Goal 253 :=
  certify 253 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_248 (join b249_252 (leaf 2003))))))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c254 : Goal 254 :=
  certify 254 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_248 (join b249_252 (join (leaf 1607) (leaf 2423)))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c255 : Goal 255 :=
  certify 255 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_248 (join b249_252 (join b253_254 (leaf 2017)))))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c256 : Goal 256 :=
  certify 256 (join b1_128 (join b129_192 (join b193_224 (join b225_240 (join b241_248 (join b249_252 (join b253_254 (join (leaf 1613) (leaf 3257))))))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c257 : Goal 257 :=
  certify 257 (join b1_256 (leaf 2837)) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c258 : Goal 258 :=
  certify 258 (join b1_256 (join (leaf 1621) (leaf 5821))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c259 : Goal 259 :=
  certify 259 (join b1_256 (join b257_258 (leaf 4973))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c260 : Goal 260 :=
  certify 260 (join b1_256 (join b257_258 (join (leaf 1637) (leaf 2381)))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c261 : Goal 261 :=
  certify 261 (join b1_256 (join b257_260 (leaf 5527))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c262 : Goal 262 :=
  certify 262 (join b1_256 (join b257_260 (join (leaf 1663) (leaf 1933)))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c263 : Goal 263 :=
  certify 263 (join b1_256 (join b257_260 (join b261_262 (leaf 2339)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c264 : Goal 264 :=
  certify 264 (join b1_256 (join b257_260 (join b261_262 (join (leaf 1669) (leaf 2153))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c265 : Goal 265 :=
  certify 265 (join b1_256 (join b257_264 (leaf 2879))) 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c266 : Goal 266 :=
  certify 266 (join b1_256 (join b257_264 (join (leaf 1697) (leaf 1979)))) 46 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c267 : Goal 267 :=
  certify 267 (join b1_256 (join b257_264 (join b265_266 (leaf 2657)))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c268 : Goal 268 :=
  certify 268 (join b1_256 (join b257_264 (join b265_266 (join (leaf 1709) (leaf 2269))))) 22 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c269 : Goal 269 :=
  certify 269 (join b1_256 (join b257_264 (join b265_268 (leaf 2293)))) 30 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c270 : Goal 270 :=
  certify 270 (join b1_256 (join b257_264 (join b265_268 (join (leaf 1723) (leaf 2003))))) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c271 : Goal 271 :=
  certify 271 (join b1_256 (join b257_264 (join b265_268 (join b269_270 (leaf 2131))))) 83 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c272 : Goal 272 :=
  certify 272 (join b1_256 (join b257_264 (join b265_268 (join b269_270 (join (leaf 1741) (leaf 3677)))))) 42 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c273 : Goal 273 :=
  certify 273 (join b1_256 (join b257_272 (leaf 2371))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c274 : Goal 274 :=
  certify 274 (join b1_256 (join b257_272 (join (leaf 1753) (leaf 7459)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c275 : Goal 275 :=
  certify 275 (join b1_256 (join b257_272 (join b273_274 (leaf 1823)))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c276 : Goal 276 :=
  certify 276 (join b1_256 (join b257_272 (join b273_274 (join (leaf 1777) (leaf 2741))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c277 : Goal 277 :=
  certify 277 (join b1_256 (join b257_272 (join b273_276 (leaf 3457)))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c278 : Goal 278 :=
  certify 278 (join b1_256 (join b257_272 (join b273_276 (join (leaf 1787) (leaf 2113))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c279 : Goal 279 :=
  certify 279 (join b1_256 (join b257_272 (join b273_276 (join b277_278 (leaf 3727))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c280 : Goal 280 :=
  certify 280 (join b1_256 (join b257_272 (join b273_276 (join b277_278 (join (leaf 1801) (leaf 3301)))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c281 : Goal 281 :=
  certify 281 (join b1_256 (join b257_272 (join b273_280 (leaf 2711)))) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c282 : Goal 282 :=
  certify 282 (join b1_256 (join b257_272 (join b273_280 (join (leaf 1823) (leaf 3109))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c283 : Goal 283 :=
  certify 283 (join b1_256 (join b257_272 (join b273_280 (join b281_282 (leaf 3109))))) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c284 : Goal 284 :=
  certify 284 (join b1_256 (join b257_272 (join b273_280 (join b281_282 (join (leaf 1847) (leaf 2791)))))) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c285 : Goal 285 :=
  certify 285 (join b1_256 (join b257_272 (join b273_280 (join b281_284 (leaf 5501))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c286 : Goal 286 :=
  certify 286 (join b1_256 (join b257_272 (join b273_280 (join b281_284 (join (leaf 1867) (leaf 8101)))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c287 : Goal 287 :=
  certify 287 (join b1_256 (join b257_272 (join b273_280 (join b281_284 (join b285_286 (leaf 2311)))))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c288 : Goal 288 :=
  certify 288 (join b1_256 (join b257_272 (join b273_280 (join b281_284 (join b285_286 (join (leaf 1873) (leaf 4273))))))) 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c289 : Goal 289 :=
  certify 289 (join b1_256 (join b257_288 (leaf 2969))) 58 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c290 : Goal 290 :=
  certify 290 (join b1_256 (join b257_288 (join (leaf 1879) (leaf 3119)))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c291 : Goal 291 :=
  certify 291 (join b1_256 (join b257_288 (join b289_290 (leaf 2243)))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c292 : Goal 292 :=
  certify 292 (join b1_256 (join b257_288 (join b289_290 (join (leaf 1901) (leaf 2351))))) 23 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c293 : Goal 293 :=
  certify 293 (join b1_256 (join b257_288 (join b289_292 (leaf 2287)))) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c294 : Goal 294 :=
  certify 294 (join b1_256 (join b257_288 (join b289_292 (join (leaf 1913) (leaf 2423))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c295 : Goal 295 :=
  certify 295 (join b1_256 (join b257_288 (join b289_292 (join b293_294 (leaf 4253))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c296 : Goal 296 :=
  certify 296 (join b1_256 (join b257_288 (join b289_292 (join b293_294 (join (leaf 1933) (leaf 3331)))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c297 : Goal 297 :=
  certify 297 (join b1_256 (join b257_288 (join b289_296 (leaf 3617)))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c298 : Goal 298 :=
  certify 298 (join b1_256 (join b257_288 (join b289_296 (join (leaf 1951) (leaf 2903))))) 44 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c299 : Goal 299 :=
  certify 299 (join b1_256 (join b257_288 (join b289_296 (join b297_298 (leaf 2371))))) 38 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c300 : Goal 300 :=
  certify 300 (join b1_256 (join b257_288 (join b289_296 (join b297_298 (join (leaf 1979) (leaf 3457)))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c301 : Goal 301 :=
  certify 301 (join b1_256 (join b257_288 (join b289_296 (join b297_300 (leaf 2179))))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c302 : Goal 302 :=
  certify 302 (join b1_256 (join b257_288 (join b289_296 (join b297_300 (join (leaf 1993) (leaf 2473)))))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c303 : Goal 303 :=
  certify 303 (join b1_256 (join b257_288 (join b289_296 (join b297_300 (join b301_302 (leaf 2179)))))) 22 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c304 : Goal 304 :=
  certify 304 (join b1_256 (join b257_288 (join b289_296 (join b297_300 (join b301_302 (join (leaf 1999) (leaf 2441))))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c305 : Goal 305 :=
  certify 305 (join b1_256 (join b257_288 (join b289_304 (leaf 3209)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c306 : Goal 306 :=
  certify 306 (join b1_256 (join b257_288 (join b289_304 (join (leaf 2011) (leaf 2099))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c307 : Goal 307 :=
  certify 307 (join b1_256 (join b257_288 (join b289_304 (join b305_306 (leaf 3583))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c308 : Goal 308 :=
  certify 308 (join b1_256 (join b257_288 (join b289_304 (join b305_306 (join (leaf 2027) (leaf 2237)))))) 39 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c309 : Goal 309 :=
  certify 309 (join b1_256 (join b257_288 (join b289_304 (join b305_308 (leaf 2411))))) 79 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c310 : Goal 310 :=
  certify 310 (join b1_256 (join b257_288 (join b289_304 (join b305_308 (join (leaf 2039) (leaf 2557)))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c311 : Goal 311 :=
  certify 311 (join b1_256 (join b257_288 (join b289_304 (join b305_308 (join b309_310 (leaf 2381)))))) 23 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c312 : Goal 312 :=
  certify 312 (join b1_256 (join b257_288 (join b289_304 (join b305_308 (join b309_310 (join (leaf 2063) (leaf 2267))))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c313 : Goal 313 :=
  certify 313 (join b1_256 (join b257_288 (join b289_304 (join b305_312 (leaf 3257))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c314 : Goal 314 :=
  certify 314 (join b1_256 (join b257_288 (join b289_304 (join b305_312 (join (leaf 2081) (leaf 2243)))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c315 : Goal 315 :=
  certify 315 (join b1_256 (join b257_288 (join b289_304 (join b305_312 (join b313_314 (leaf 3169)))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c316 : Goal 316 :=
  certify 316 (join b1_256 (join b257_288 (join b289_304 (join b305_312 (join b313_314 (join (leaf 2087) (leaf 2551))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c317 : Goal 317 :=
  certify 317 (join b1_256 (join b257_288 (join b289_304 (join b305_312 (join b313_316 (leaf 2273)))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c318 : Goal 318 :=
  certify 318 (join b1_256 (join b257_288 (join b289_304 (join b305_312 (join b313_316 (join (leaf 2099) (leaf 2689))))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c319 : Goal 319 :=
  certify 319 (join b1_256 (join b257_288 (join b289_304 (join b305_312 (join b313_316 (join b317_318 (leaf 2473))))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c320 : Goal 320 :=
  certify 320 (join b1_256 (join b257_288 (join b289_304 (join b305_312 (join b313_316 (join b317_318 (join (leaf 2113) (leaf 2683)))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c321 : Goal 321 :=
  certify 321 (join b1_256 (join b257_320 (leaf 2333))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c322 : Goal 322 :=
  certify 322 (join b1_256 (join b257_320 (join (leaf 2131) (leaf 4721)))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c323 : Goal 323 :=
  certify 323 (join b1_256 (join b257_320 (join b321_322 (leaf 3083)))) 26 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c324 : Goal 324 :=
  certify 324 (join b1_256 (join b257_320 (join b321_322 (join (leaf 2141) (leaf 2411))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c325 : Goal 325 :=
  certify 325 (join b1_256 (join b257_320 (join b321_324 (leaf 3271)))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c326 : Goal 326 :=
  certify 326 (join b1_256 (join b257_320 (join b321_324 (join (leaf 2153) (leaf 2671))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c327 : Goal 327 :=
  certify 327 (join b1_256 (join b257_320 (join b321_324 (join b325_326 (leaf 3217))))) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c328 : Goal 328 :=
  certify 328 (join b1_256 (join b257_320 (join b321_324 (join b325_326 (join (leaf 2179) (leaf 3389)))))) 28 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c329 : Goal 329 :=
  certify 329 (join b1_256 (join b257_320 (join b321_328 (leaf 3407)))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c330 : Goal 330 :=
  certify 330 (join b1_256 (join b257_320 (join b321_328 (join (leaf 2207) (leaf 4021))))) 23 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c331 : Goal 331 :=
  certify 331 (join b1_256 (join b257_320 (join b321_328 (join b329_330 (leaf 2909))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c332 : Goal 332 :=
  certify 332 (join b1_256 (join b257_320 (join b321_328 (join b329_330 (join (leaf 2221) (leaf 3671)))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c333 : Goal 333 :=
  certify 333 (join b1_256 (join b257_320 (join b321_328 (join b329_332 (leaf 4861))))) 22 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c334 : Goal 334 :=
  certify 334 (join b1_256 (join b257_320 (join b321_328 (join b329_332 (join (leaf 2239) (leaf 2927)))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c335 : Goal 335 :=
  certify 335 (join b1_256 (join b257_320 (join b321_328 (join b329_332 (join b333_334 (leaf 2551)))))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c336 : Goal 336 :=
  certify 336 (join b1_256 (join b257_320 (join b321_328 (join b329_332 (join b333_334 (join (leaf 2251) (leaf 2309))))))) 23 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c337 : Goal 337 :=
  certify 337 (join b1_256 (join b257_320 (join b321_336 (leaf 4001)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c338 : Goal 338 :=
  certify 338 (join b1_256 (join b257_320 (join b321_336 (join (leaf 2269) (leaf 2657))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c339 : Goal 339 :=
  certify 339 (join b1_256 (join b257_320 (join b321_336 (join b337_338 (leaf 3079))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c340 : Goal 340 :=
  certify 340 (join b1_256 (join b257_320 (join b321_336 (join b337_338 (join (leaf 2281) (leaf 2309)))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c341 : Goal 341 :=
  certify 341 (join b1_256 (join b257_320 (join b321_336 (join b337_340 (leaf 4127))))) 22 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c342 : Goal 342 :=
  certify 342 (join b1_256 (join b257_320 (join b321_336 (join b337_340 (join (leaf 2293) (leaf 2557)))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c343 : Goal 343 :=
  certify 343 (join b1_256 (join b257_320 (join b321_336 (join b337_340 (join b341_342 (leaf 4621)))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c344 : Goal 344 :=
  certify 344 (join b1_256 (join b257_320 (join b321_336 (join b337_340 (join b341_342 (join (leaf 2309) (leaf 5953))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c345 : Goal 345 :=
  certify 345 (join b1_256 (join b257_320 (join b321_336 (join b337_344 (leaf 2399))))) 42 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c346 : Goal 346 :=
  certify 346 (join b1_256 (join b257_320 (join b321_336 (join b337_344 (join (leaf 2333) (leaf 3331)))))) 39 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c347 : Goal 347 :=
  certify 347 (join b1_256 (join b257_320 (join b321_336 (join b337_344 (join b345_346 (leaf 3373)))))) 42 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c348 : Goal 348 :=
  certify 348 (join b1_256 (join b257_320 (join b321_336 (join b337_344 (join b345_346 (join (leaf 2341) (leaf 3181))))))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c349 : Goal 349 :=
  certify 349 (join b1_256 (join b257_320 (join b321_336 (join b337_344 (join b345_348 (leaf 2617)))))) 56 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c350 : Goal 350 :=
  certify 350 (join b1_256 (join b257_320 (join b321_336 (join b337_344 (join b345_348 (join (leaf 2351) (leaf 2887))))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c351 : Goal 351 :=
  certify 351 (join b1_256 (join b257_320 (join b321_336 (join b337_344 (join b345_348 (join b349_350 (leaf 3911))))))) 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c352 : Goal 352 :=
  certify 352 (join b1_256 (join b257_320 (join b321_336 (join b337_344 (join b345_348 (join b349_350 (join (leaf 2371) (leaf 3083)))))))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c353 : Goal 353 :=
  certify 353 (join b1_256 (join b257_320 (join b321_352 (leaf 2551)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c354 : Goal 354 :=
  certify 354 (join b1_256 (join b257_320 (join b321_352 (join (leaf 2381) (leaf 3251))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c355 : Goal 355 :=
  certify 355 (join b1_256 (join b257_320 (join b321_352 (join b353_354 (leaf 3821))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c356 : Goal 356 :=
  certify 356 (join b1_256 (join b257_320 (join b321_352 (join b353_354 (join (leaf 2389) (leaf 2593)))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c357 : Goal 357 :=
  certify 357 (join b1_256 (join b257_320 (join b321_352 (join b353_356 (leaf 3343))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c358 : Goal 358 :=
  certify 358 (join b1_256 (join b257_320 (join b321_352 (join b353_356 (join (leaf 2399) (leaf 3457)))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c359 : Goal 359 :=
  certify 359 (join b1_256 (join b257_320 (join b321_352 (join b353_356 (join b357_358 (leaf 2459)))))) 39 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c360 : Goal 360 :=
  certify 360 (join b1_256 (join b257_320 (join b321_352 (join b353_356 (join b357_358 (join (leaf 2417) (leaf 2543))))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c361 : Goal 361 :=
  certify 361 (join b1_256 (join b257_320 (join b321_352 (join b353_360 (leaf 2797))))) 23 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c362 : Goal 362 :=
  certify 362 (join b1_256 (join b257_320 (join b321_352 (join b353_360 (join (leaf 2437) (leaf 4243)))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c363 : Goal 363 :=
  certify 363 (join b1_256 (join b257_320 (join b321_352 (join b353_360 (join b361_362 (leaf 2917)))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c364 : Goal 364 :=
  certify 364 (join b1_256 (join b257_320 (join b321_352 (join b353_360 (join b361_362 (join (leaf 2447) (leaf 4159))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c365 : Goal 365 :=
  certify 365 (join b1_256 (join b257_320 (join b321_352 (join b353_360 (join b361_364 (leaf 2671)))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c366 : Goal 366 :=
  certify 366 (join b1_256 (join b257_320 (join b321_352 (join b353_360 (join b361_364 (join (leaf 2467) (leaf 2909))))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c367 : Goal 367 :=
  certify 367 (join b1_256 (join b257_320 (join b321_352 (join b353_360 (join b361_364 (join b365_366 (leaf 6581))))))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c368 : Goal 368 :=
  certify 368 (join b1_256 (join b257_320 (join b321_352 (join b353_360 (join b361_364 (join b365_366 (join (leaf 2477) (leaf 6221)))))))) 28 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c369 : Goal 369 :=
  certify 369 (join b1_256 (join b257_320 (join b321_352 (join b353_368 (leaf 2707))))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c370 : Goal 370 :=
  certify 370 (join b1_256 (join b257_320 (join b321_352 (join b353_368 (join (leaf 2521) (leaf 4259)))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c371 : Goal 371 :=
  certify 371 (join b1_256 (join b257_320 (join b321_352 (join b353_368 (join b369_370 (leaf 3547)))))) 35 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c372 : Goal 372 :=
  certify 372 (join b1_256 (join b257_320 (join b321_352 (join b353_368 (join b369_370 (join (leaf 2539) (leaf 3167))))))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c373 : Goal 373 :=
  certify 373 (join b1_256 (join b257_320 (join b321_352 (join b353_368 (join b369_372 (leaf 2557)))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c374 : Goal 374 :=
  certify 374 (join b1_256 (join b257_320 (join b321_352 (join b353_368 (join b369_372 (join (leaf 2549) (leaf 4027))))))) 30 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c375 : Goal 375 :=
  certify 375 (join b1_256 (join b257_320 (join b321_352 (join b353_368 (join b369_372 (join b373_374 (leaf 2789))))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c376 : Goal 376 :=
  certify 376 (join b1_256 (join b257_320 (join b321_352 (join b353_368 (join b369_372 (join b373_374 (join (leaf 2557) (leaf 2711)))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c377 : Goal 377 :=
  certify 377 (join b1_256 (join b257_320 (join b321_352 (join b353_368 (join b369_376 (leaf 3469)))))) 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c378 : Goal 378 :=
  certify 378 (join b1_256 (join b257_320 (join b321_352 (join b353_368 (join b369_376 (join (leaf 2591) (leaf 4721))))))) 56 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c379 : Goal 379 :=
  certify 379 (join b1_256 (join b257_320 (join b321_352 (join b353_368 (join b369_376 (join b377_378 (leaf 3319))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c380 : Goal 380 :=
  certify 380 (join b1_256 (join b257_320 (join b321_352 (join b353_368 (join b369_376 (join b377_378 (join (leaf 2609) (leaf 3331)))))))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c381 : Goal 381 :=
  certify 381 (join b1_256 (join b257_320 (join b321_352 (join b353_368 (join b369_376 (join b377_380 (leaf 3947))))))) 43 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c382 : Goal 382 :=
  certify 382 (join b1_256 (join b257_320 (join b321_352 (join b353_368 (join b369_376 (join b377_380 (join (leaf 2621) (leaf 6217)))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c383 : Goal 383 :=
  certify 383 (join b1_256 (join b257_320 (join b321_352 (join b353_368 (join b369_376 (join b377_380 (join b381_382 (leaf 7333)))))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c384 : Goal 384 :=
  certify 384 (join b1_256 (join b257_320 (join b321_352 (join b353_368 (join b369_376 (join b377_380 (join b381_382 (join (leaf 2647) (leaf 2657))))))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c385 : Goal 385 :=
  certify 385 (join b1_256 (join b257_384 (leaf 3767))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c386 : Goal 386 :=
  certify 386 (join b1_256 (join b257_384 (join (leaf 2659) (leaf 2819)))) 34 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c387 : Goal 387 :=
  certify 387 (join b1_256 (join b257_384 (join b385_386 (leaf 4483)))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c388 : Goal 388 :=
  certify 388 (join b1_256 (join b257_384 (join b385_386 (join (leaf 2671) (leaf 4127))))) 26 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c389 : Goal 389 :=
  certify 389 (join b1_256 (join b257_384 (join b385_388 (leaf 7079)))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c390 : Goal 390 :=
  certify 390 (join b1_256 (join b257_384 (join b385_388 (join (leaf 2683) (leaf 3221))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c391 : Goal 391 :=
  certify 391 (join b1_256 (join b257_384 (join b385_388 (join b389_390 (leaf 3023))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c392 : Goal 392 :=
  certify 392 (join b1_256 (join b257_384 (join b385_388 (join b389_390 (join (leaf 2689) (leaf 6079)))))) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c393 : Goal 393 :=
  certify 393 (join b1_256 (join b257_384 (join b385_392 (leaf 2711)))) 43 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c394 : Goal 394 :=
  certify 394 (join b1_256 (join b257_384 (join b385_392 (join (leaf 2699) (leaf 6101))))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c395 : Goal 395 :=
  certify 395 (join b1_256 (join b257_384 (join b385_392 (join b393_394 (leaf 3931))))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c396 : Goal 396 :=
  certify 396 (join b1_256 (join b257_384 (join b385_392 (join b393_394 (join (leaf 2711) (leaf 4219)))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c397 : Goal 397 :=
  certify 397 (join b1_256 (join b257_384 (join b385_392 (join b393_396 (leaf 3061))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c398 : Goal 398 :=
  certify 398 (join b1_256 (join b257_384 (join b385_392 (join b393_396 (join (leaf 2719) (leaf 2953)))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c399 : Goal 399 :=
  certify 399 (join b1_256 (join b257_384 (join b385_392 (join b393_396 (join b397_398 (leaf 4603)))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c400 : Goal 400 :=
  certify 400 (join b1_256 (join b257_384 (join b385_392 (join b393_396 (join b397_398 (join (leaf 2731) (leaf 4093))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c401 : Goal 401 :=
  certify 401 (join b1_256 (join b257_384 (join b385_400 (leaf 6343)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c402 : Goal 402 :=
  certify 402 (join b1_256 (join b257_384 (join b385_400 (join (leaf 2749) (leaf 3001))))) 71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c403 : Goal 403 :=
  certify 403 (join b1_256 (join b257_384 (join b385_400 (join b401_402 (leaf 3307))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c404 : Goal 404 :=
  certify 404 (join b1_256 (join b257_384 (join b385_400 (join b401_402 (join (leaf 2767) (leaf 8419)))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c405 : Goal 405 :=
  certify 405 (join b1_256 (join b257_384 (join b385_400 (join b401_404 (leaf 5449))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c406 : Goal 406 :=
  certify 406 (join b1_256 (join b257_384 (join b385_400 (join b401_404 (join (leaf 2789) (leaf 5407)))))) 43 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c407 : Goal 407 :=
  certify 407 (join b1_256 (join b257_384 (join b385_400 (join b401_404 (join b405_406 (leaf 3343)))))) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c408 : Goal 408 :=
  certify 408 (join b1_256 (join b257_384 (join b385_400 (join b401_404 (join b405_406 (join (leaf 2797) (leaf 3457))))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c409 : Goal 409 :=
  certify 409 (join b1_256 (join b257_384 (join b385_400 (join b401_408 (leaf 4679))))) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c410 : Goal 410 :=
  certify 410 (join b1_256 (join b257_384 (join b385_400 (join b401_408 (join (leaf 2803) (leaf 5059)))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c411 : Goal 411 :=
  certify 411 (join b1_256 (join b257_384 (join b385_400 (join b401_408 (join b409_410 (leaf 4253)))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c412 : Goal 412 :=
  certify 412 (join b1_256 (join b257_384 (join b385_400 (join b401_408 (join b409_410 (join (leaf 2833) (leaf 3307))))))) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c413 : Goal 413 :=
  certify 413 (join b1_256 (join b257_384 (join b385_400 (join b401_408 (join b409_412 (leaf 4513)))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c414 : Goal 414 :=
  certify 414 (join b1_256 (join b257_384 (join b385_400 (join b401_408 (join b409_412 (join (leaf 2843) (leaf 4229))))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c415 : Goal 415 :=
  certify 415 (join b1_256 (join b257_384 (join b385_400 (join b401_408 (join b409_412 (join b413_414 (leaf 4051))))))) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c416 : Goal 416 :=
  certify 416 (join b1_256 (join b257_384 (join b385_400 (join b401_408 (join b409_412 (join b413_414 (join (leaf 2857) (leaf 3407)))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c417 : Goal 417 :=
  certify 417 (join b1_256 (join b257_384 (join b385_416 (leaf 4091)))) 43 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c418 : Goal 418 :=
  certify 418 (join b1_256 (join b257_384 (join b385_416 (join (leaf 2879) (leaf 3121))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c419 : Goal 419 :=
  certify 419 (join b1_256 (join b257_384 (join b385_416 (join b417_418 (leaf 3719))))) 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c420 : Goal 420 :=
  certify 420 (join b1_256 (join b257_384 (join b385_416 (join b417_418 (join (leaf 2897) (leaf 9533)))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c421 : Goal 421 :=
  certify 421 (join b1_256 (join b257_384 (join b385_416 (join b417_420 (leaf 3943))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c422 : Goal 422 :=
  certify 422 (join b1_256 (join b257_384 (join b385_416 (join b417_420 (join (leaf 2909) (leaf 5281)))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c423 : Goal 423 :=
  certify 423 (join b1_256 (join b257_384 (join b385_416 (join b417_420 (join b421_422 (leaf 3079)))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c424 : Goal 424 :=
  certify 424 (join b1_256 (join b257_384 (join b385_416 (join b417_420 (join b421_422 (join (leaf 2927) (leaf 4789))))))) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c425 : Goal 425 :=
  certify 425 (join b1_256 (join b257_384 (join b385_416 (join b417_424 (leaf 3659))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c426 : Goal 426 :=
  certify 426 (join b1_256 (join b257_384 (join b385_416 (join b417_424 (join (leaf 2953) (leaf 4339)))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c427 : Goal 427 :=
  certify 427 (join b1_256 (join b257_384 (join b385_416 (join b417_424 (join b425_426 (leaf 5897)))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c428 : Goal 428 :=
  certify 428 (join b1_256 (join b257_384 (join b385_416 (join b417_424 (join b425_426 (join (leaf 2963) (leaf 3391))))))) 22 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c429 : Goal 429 :=
  certify 429 (join b1_256 (join b257_384 (join b385_416 (join b417_424 (join b425_428 (leaf 4027)))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c430 : Goal 430 :=
  certify 430 (join b1_256 (join b257_384 (join b385_416 (join b417_424 (join b425_428 (join (leaf 2971) (leaf 4003))))))) 63 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c431 : Goal 431 :=
  certify 431 (join b1_256 (join b257_384 (join b385_416 (join b417_424 (join b425_428 (join b429_430 (leaf 3203))))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c432 : Goal 432 :=
  certify 432 (join b1_256 (join b257_384 (join b385_416 (join b417_424 (join b425_428 (join b429_430 (join (leaf 3001) (leaf 4201)))))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c433 : Goal 433 :=
  certify 433 (join b1_256 (join b257_384 (join b385_416 (join b417_432 (leaf 3259))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c434 : Goal 434 :=
  certify 434 (join b1_256 (join b257_384 (join b385_416 (join b417_432 (join (leaf 3019) (leaf 5807)))))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c435 : Goal 435 :=
  certify 435 (join b1_256 (join b257_384 (join b385_416 (join b417_432 (join b433_434 (leaf 5009)))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c436 : Goal 436 :=
  certify 436 (join b1_256 (join b257_384 (join b385_416 (join b417_432 (join b433_434 (join (leaf 3037) (leaf 5813))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c437 : Goal 437 :=
  certify 437 (join b1_256 (join b257_384 (join b385_416 (join b417_432 (join b433_436 (leaf 4289)))))) 35 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c438 : Goal 438 :=
  certify 438 (join b1_256 (join b257_384 (join b385_416 (join b417_432 (join b433_436 (join (leaf 3049) (leaf 3331))))))) 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c439 : Goal 439 :=
  certify 439 (join b1_256 (join b257_384 (join b385_416 (join b417_432 (join b433_436 (join b437_438 (leaf 4597))))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c440 : Goal 440 :=
  certify 440 (join b1_256 (join b257_384 (join b385_416 (join b417_432 (join b433_436 (join b437_438 (join (leaf 3067) (leaf 5197)))))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c441 : Goal 441 :=
  certify 441 (join b1_256 (join b257_384 (join b385_416 (join b417_432 (join b433_440 (leaf 3559)))))) 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c442 : Goal 442 :=
  certify 442 (join b1_256 (join b257_384 (join b385_416 (join b417_432 (join b433_440 (join (leaf 3083) (leaf 5827))))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c443 : Goal 443 :=
  certify 443 (join b1_256 (join b257_384 (join b385_416 (join b417_432 (join b433_440 (join b441_442 (leaf 3559))))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c444 : Goal 444 :=
  certify 444 (join b1_256 (join b257_384 (join b385_416 (join b417_432 (join b433_440 (join b441_442 (join (leaf 3109) (leaf 4447)))))))) 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c445 : Goal 445 :=
  certify 445 (join b1_256 (join b257_384 (join b385_416 (join b417_432 (join b433_440 (join b441_444 (leaf 5279))))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c446 : Goal 446 :=
  certify 446 (join b1_256 (join b257_384 (join b385_416 (join b417_432 (join b433_440 (join b441_444 (join (leaf 3121) (leaf 15859)))))))) 55 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c447 : Goal 447 :=
  certify 447 (join b1_256 (join b257_384 (join b385_416 (join b417_432 (join b433_440 (join b441_444 (join b445_446 (leaf 5347)))))))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c448 : Goal 448 :=
  certify 448 (join b1_256 (join b257_384 (join b385_416 (join b417_432 (join b433_440 (join b441_444 (join b445_446 (join (leaf 3163) (leaf 4349))))))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c449 : Goal 449 :=
  certify 449 (join b1_256 (join b257_384 (join b385_448 (leaf 6863)))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c450 : Goal 450 :=
  certify 450 (join b1_256 (join b257_384 (join b385_448 (join (leaf 3169) (leaf 11833))))) 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c451 : Goal 451 :=
  certify 451 (join b1_256 (join b257_384 (join b385_448 (join b449_450 (leaf 4241))))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c452 : Goal 452 :=
  certify 452 (join b1_256 (join b257_384 (join b385_448 (join b449_450 (join (leaf 3187) (leaf 3719)))))) 22 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c453 : Goal 453 :=
  certify 453 (join b1_256 (join b257_384 (join b385_448 (join b449_452 (leaf 3863))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c454 : Goal 454 :=
  certify 454 (join b1_256 (join b257_384 (join b385_448 (join b449_452 (join (leaf 3203) (leaf 3671)))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c455 : Goal 455 :=
  certify 455 (join b1_256 (join b257_384 (join b385_448 (join b449_452 (join b453_454 (leaf 5179)))))) 22 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c456 : Goal 456 :=
  certify 456 (join b1_256 (join b257_384 (join b385_448 (join b449_452 (join b453_454 (join (leaf 3217) (leaf 4889))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c457 : Goal 457 :=
  certify 457 (join b1_256 (join b257_384 (join b385_448 (join b449_456 (leaf 3229))))) 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c458 : Goal 458 :=
  certify 458 (join b1_256 (join b257_384 (join b385_448 (join b449_456 (join (leaf 3229) (leaf 4421)))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c459 : Goal 459 :=
  certify 459 (join b1_256 (join b257_384 (join b385_448 (join b449_456 (join b457_458 (leaf 4051)))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c460 : Goal 460 :=
  certify 460 (join b1_256 (join b257_384 (join b385_448 (join b449_456 (join b457_458 (join (leaf 3253) (leaf 3307))))))) 42 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c461 : Goal 461 :=
  certify 461 (join b1_256 (join b257_384 (join b385_448 (join b449_456 (join b457_460 (leaf 4517)))))) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c462 : Goal 462 :=
  certify 462 (join b1_256 (join b257_384 (join b385_448 (join b449_456 (join b457_460 (join (leaf 3259) (leaf 3613))))))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c463 : Goal 463 :=
  certify 463 (join b1_256 (join b257_384 (join b385_448 (join b449_456 (join b457_460 (join b461_462 (leaf 3671))))))) 34 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c464 : Goal 464 :=
  certify 464 (join b1_256 (join b257_384 (join b385_448 (join b449_456 (join b457_460 (join b461_462 (join (leaf 3299) (leaf 3833)))))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c465 : Goal 465 :=
  certify 465 (join b1_256 (join b257_384 (join b385_448 (join b449_464 (leaf 4153))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c466 : Goal 466 :=
  certify 466 (join b1_256 (join b257_384 (join b385_448 (join b449_464 (join (leaf 3307) (leaf 5783)))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c467 : Goal 467 :=
  certify 467 (join b1_256 (join b257_384 (join b385_448 (join b449_464 (join b465_466 (leaf 4211)))))) 23 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c468 : Goal 468 :=
  certify 468 (join b1_256 (join b257_384 (join b385_448 (join b449_464 (join b465_466 (join (leaf 3319) (leaf 4253))))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c469 : Goal 469 :=
  certify 469 (join b1_256 (join b257_384 (join b385_448 (join b449_464 (join b465_468 (leaf 9497)))))) 30 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c470 : Goal 470 :=
  certify 470 (join b1_256 (join b257_384 (join b385_448 (join b449_464 (join b465_468 (join (leaf 3329) (leaf 3659))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c471 : Goal 471 :=
  certify 471 (join b1_256 (join b257_384 (join b385_448 (join b449_464 (join b465_468 (join b469_470 (leaf 13103))))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c472 : Goal 472 :=
  certify 472 (join b1_256 (join b257_384 (join b385_448 (join b449_464 (join b465_468 (join b469_470 (join (leaf 3343) (leaf 3529)))))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c473 : Goal 473 :=
  certify 473 (join b1_256 (join b257_384 (join b385_448 (join b449_464 (join b465_472 (leaf 6247)))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c474 : Goal 474 :=
  certify 474 (join b1_256 (join b257_384 (join b385_448 (join b449_464 (join b465_472 (join (leaf 3359) (leaf 8273))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c475 : Goal 475 :=
  certify 475 (join b1_256 (join b257_384 (join b385_448 (join b449_464 (join b465_472 (join b473_474 (leaf 3671))))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c476 : Goal 476 :=
  certify 476 (join b1_256 (join b257_384 (join b385_448 (join b449_464 (join b465_472 (join b473_474 (join (leaf 3371) (leaf 7393)))))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c477 : Goal 477 :=
  certify 477 (join b1_256 (join b257_384 (join b385_448 (join b449_464 (join b465_472 (join b473_476 (leaf 4091))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c478 : Goal 478 :=
  certify 478 (join b1_256 (join b257_384 (join b385_448 (join b449_464 (join b465_472 (join b473_476 (join (leaf 3389) (leaf 4363)))))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c479 : Goal 479 :=
  certify 479 (join b1_256 (join b257_384 (join b385_448 (join b449_464 (join b465_472 (join b473_476 (join b477_478 (leaf 3571)))))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c480 : Goal 480 :=
  certify 480 (join b1_256 (join b257_384 (join b385_448 (join b449_464 (join b465_472 (join b473_476 (join b477_478 (join (leaf 3407) (leaf 3907))))))))) 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c481 : Goal 481 :=
  certify 481 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (leaf 4943))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c482 : Goal 482 :=
  certify 482 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join (leaf 3433) (leaf 4649)))))) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c483 : Goal 483 :=
  certify 483 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_482 (leaf 3911)))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c484 : Goal 484 :=
  certify 484 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_482 (join (leaf 3457) (leaf 6427))))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c485 : Goal 485 :=
  certify 485 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_484 (leaf 5903)))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c486 : Goal 486 :=
  certify 486 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_484 (join (leaf 3463) (leaf 7253))))))) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c487 : Goal 487 :=
  certify 487 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_484 (join b485_486 (leaf 4159))))))) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c488 : Goal 488 :=
  certify 488 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_484 (join b485_486 (join (leaf 3469) (leaf 4261)))))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c489 : Goal 489 :=
  certify 489 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_488 (leaf 5839)))))) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c490 : Goal 490 :=
  certify 490 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_488 (join (leaf 3499) (leaf 4093))))))) 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c491 : Goal 491 :=
  certify 491 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_488 (join b489_490 (leaf 4691))))))) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c492 : Goal 492 :=
  certify 492 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_488 (join b489_490 (join (leaf 3517) (leaf 3623)))))))) 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c493 : Goal 493 :=
  certify 493 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_488 (join b489_492 (leaf 4441))))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c494 : Goal 494 :=
  certify 494 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_488 (join b489_492 (join (leaf 3529) (leaf 4517)))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c495 : Goal 495 :=
  certify 495 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_488 (join b489_492 (join b493_494 (leaf 3673)))))))) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c496 : Goal 496 :=
  certify 496 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_488 (join b489_492 (join b493_494 (join (leaf 3539) (leaf 4073))))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c497 : Goal 497 :=
  certify 497 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_496 (leaf 7681)))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c498 : Goal 498 :=
  certify 498 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_496 (join (leaf 3547) (leaf 8293))))))) 35 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c499 : Goal 499 :=
  certify 499 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_496 (join b497_498 (leaf 10903))))))) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c500 : Goal 500 :=
  certify 500 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_496 (join b497_498 (join (leaf 3559) (leaf 5081)))))))) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c501 : Goal 501 :=
  certify 501 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_496 (join b497_500 (leaf 3659))))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c502 : Goal 502 :=
  certify 502 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_496 (join b497_500 (join (leaf 3581) (leaf 5851)))))))) 39 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c503 : Goal 503 :=
  certify 503 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_496 (join b497_500 (join b501_502 (leaf 4073)))))))) 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c504 : Goal 504 :=
  certify 504 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_496 (join b497_500 (join b501_502 (join (leaf 3593) (leaf 4129))))))))) 43 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c505 : Goal 505 :=
  certify 505 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_496 (join b497_504 (leaf 5843))))))) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c506 : Goal 506 :=
  certify 506 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_496 (join b497_504 (join (leaf 3613) (leaf 4243)))))))) 23 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c507 : Goal 507 :=
  certify 507 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_496 (join b497_504 (join b505_506 (leaf 4909)))))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c508 : Goal 508 :=
  certify 508 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_496 (join b497_504 (join b505_506 (join (leaf 3623) (leaf 4583))))))))) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c509 : Goal 509 :=
  certify 509 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_496 (join b497_504 (join b505_508 (leaf 4133)))))))) 35 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c510 : Goal 510 :=
  certify 510 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_496 (join b497_504 (join b505_508 (join (leaf 3637) (leaf 3821))))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c511 : Goal 511 :=
  certify 511 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_496 (join b497_504 (join b505_508 (join b509_510 (leaf 4273))))))))) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 17000000 in
theorem c512 : Goal 512 :=
  certify 512 (join b1_256 (join b257_384 (join b385_448 (join b449_480 (join b481_496 (join b497_504 (join b505_508 (join b509_510 (join (leaf 3659) (leaf 4889)))))))))) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seg4 : ∀ i : ℕ, 4 ≤ i → i ≤ 17 → Goal i :=
  append c4 (append c5 (append c6 (append c7 (append c8 (append c9 (append c10 (append c11 (append c12 (append c13 (append c14 (append c15 (append c16 (append c17 (by intro i h₁ h₂; omega))))))))))))))

theorem seg18 : ∀ i : ℕ, 18 ≤ i → i ≤ 31 → Goal i :=
  append c18 (append c19 (append c20 (append c21 (append c22 (append c23 (append c24 (append c25 (append c26 (append c27 (append c28 (append c29 (append c30 (append c31 (by intro i h₁ h₂; omega))))))))))))))

theorem seg32 : ∀ i : ℕ, 32 ≤ i → i ≤ 45 → Goal i :=
  append c32 (append c33 (append c34 (append c35 (append c36 (append c37 (append c38 (append c39 (append c40 (append c41 (append c42 (append c43 (append c44 (append c45 (by intro i h₁ h₂; omega))))))))))))))

theorem seg46 : ∀ i : ℕ, 46 ≤ i → i ≤ 59 → Goal i :=
  append c46 (append c47 (append c48 (append c49 (append c50 (append c51 (append c52 (append c53 (append c54 (append c55 (append c56 (append c57 (append c58 (append c59 (by intro i h₁ h₂; omega))))))))))))))

theorem seg60 : ∀ i : ℕ, 60 ≤ i → i ≤ 73 → Goal i :=
  append c60 (append c61 (append c62 (append c63 (append c64 (append c65 (append c66 (append c67 (append c68 (append c69 (append c70 (append c71 (append c72 (append c73 (by intro i h₁ h₂; omega))))))))))))))

theorem seg74 : ∀ i : ℕ, 74 ≤ i → i ≤ 87 → Goal i :=
  append c74 (append c75 (append c76 (append c77 (append c78 (append c79 (append c80 (append c81 (append c82 (append c83 (append c84 (append c85 (append c86 (append c87 (by intro i h₁ h₂; omega))))))))))))))

theorem seg88 : ∀ i : ℕ, 88 ≤ i → i ≤ 101 → Goal i :=
  append c88 (append c89 (append c90 (append c91 (append c92 (append c93 (append c94 (append c95 (append c96 (append c97 (append c98 (append c99 (append c100 (append c101 (by intro i h₁ h₂; omega))))))))))))))

theorem seg102 : ∀ i : ℕ, 102 ≤ i → i ≤ 115 → Goal i :=
  append c102 (append c103 (append c104 (append c105 (append c106 (append c107 (append c108 (append c109 (append c110 (append c111 (append c112 (append c113 (append c114 (append c115 (by intro i h₁ h₂; omega))))))))))))))

theorem seg116 : ∀ i : ℕ, 116 ≤ i → i ≤ 129 → Goal i :=
  append c116 (append c117 (append c118 (append c119 (append c120 (append c121 (append c122 (append c123 (append c124 (append c125 (append c126 (append c127 (append c128 (append c129 (by intro i h₁ h₂; omega))))))))))))))

theorem seg130 : ∀ i : ℕ, 130 ≤ i → i ≤ 143 → Goal i :=
  append c130 (append c131 (append c132 (append c133 (append c134 (append c135 (append c136 (append c137 (append c138 (append c139 (append c140 (append c141 (append c142 (append c143 (by intro i h₁ h₂; omega))))))))))))))

theorem seg144 : ∀ i : ℕ, 144 ≤ i → i ≤ 157 → Goal i :=
  append c144 (append c145 (append c146 (append c147 (append c148 (append c149 (append c150 (append c151 (append c152 (append c153 (append c154 (append c155 (append c156 (append c157 (by intro i h₁ h₂; omega))))))))))))))

theorem seg158 : ∀ i : ℕ, 158 ≤ i → i ≤ 171 → Goal i :=
  append c158 (append c159 (append c160 (append c161 (append c162 (append c163 (append c164 (append c165 (append c166 (append c167 (append c168 (append c169 (append c170 (append c171 (by intro i h₁ h₂; omega))))))))))))))

theorem seg172 : ∀ i : ℕ, 172 ≤ i → i ≤ 185 → Goal i :=
  append c172 (append c173 (append c174 (append c175 (append c176 (append c177 (append c178 (append c179 (append c180 (append c181 (append c182 (append c183 (append c184 (append c185 (by intro i h₁ h₂; omega))))))))))))))

theorem seg186 : ∀ i : ℕ, 186 ≤ i → i ≤ 199 → Goal i :=
  append c186 (append c187 (append c188 (append c189 (append c190 (append c191 (append c192 (append c193 (append c194 (append c195 (append c196 (append c197 (append c198 (append c199 (by intro i h₁ h₂; omega))))))))))))))

theorem seg200 : ∀ i : ℕ, 200 ≤ i → i ≤ 213 → Goal i :=
  append c200 (append c201 (append c202 (append c203 (append c204 (append c205 (append c206 (append c207 (append c208 (append c209 (append c210 (append c211 (append c212 (append c213 (by intro i h₁ h₂; omega))))))))))))))

theorem seg214 : ∀ i : ℕ, 214 ≤ i → i ≤ 227 → Goal i :=
  append c214 (append c215 (append c216 (append c217 (append c218 (append c219 (append c220 (append c221 (append c222 (append c223 (append c224 (append c225 (append c226 (append c227 (by intro i h₁ h₂; omega))))))))))))))

theorem seg228 : ∀ i : ℕ, 228 ≤ i → i ≤ 241 → Goal i :=
  append c228 (append c229 (append c230 (append c231 (append c232 (append c233 (append c234 (append c235 (append c236 (append c237 (append c238 (append c239 (append c240 (append c241 (by intro i h₁ h₂; omega))))))))))))))

theorem seg242 : ∀ i : ℕ, 242 ≤ i → i ≤ 255 → Goal i :=
  append c242 (append c243 (append c244 (append c245 (append c246 (append c247 (append c248 (append c249 (append c250 (append c251 (append c252 (append c253 (append c254 (append c255 (by intro i h₁ h₂; omega))))))))))))))

theorem seg256 : ∀ i : ℕ, 256 ≤ i → i ≤ 269 → Goal i :=
  append c256 (append c257 (append c258 (append c259 (append c260 (append c261 (append c262 (append c263 (append c264 (append c265 (append c266 (append c267 (append c268 (append c269 (by intro i h₁ h₂; omega))))))))))))))

theorem seg270 : ∀ i : ℕ, 270 ≤ i → i ≤ 283 → Goal i :=
  append c270 (append c271 (append c272 (append c273 (append c274 (append c275 (append c276 (append c277 (append c278 (append c279 (append c280 (append c281 (append c282 (append c283 (by intro i h₁ h₂; omega))))))))))))))

theorem seg284 : ∀ i : ℕ, 284 ≤ i → i ≤ 297 → Goal i :=
  append c284 (append c285 (append c286 (append c287 (append c288 (append c289 (append c290 (append c291 (append c292 (append c293 (append c294 (append c295 (append c296 (append c297 (by intro i h₁ h₂; omega))))))))))))))

theorem seg298 : ∀ i : ℕ, 298 ≤ i → i ≤ 311 → Goal i :=
  append c298 (append c299 (append c300 (append c301 (append c302 (append c303 (append c304 (append c305 (append c306 (append c307 (append c308 (append c309 (append c310 (append c311 (by intro i h₁ h₂; omega))))))))))))))

theorem seg312 : ∀ i : ℕ, 312 ≤ i → i ≤ 325 → Goal i :=
  append c312 (append c313 (append c314 (append c315 (append c316 (append c317 (append c318 (append c319 (append c320 (append c321 (append c322 (append c323 (append c324 (append c325 (by intro i h₁ h₂; omega))))))))))))))

theorem seg326 : ∀ i : ℕ, 326 ≤ i → i ≤ 339 → Goal i :=
  append c326 (append c327 (append c328 (append c329 (append c330 (append c331 (append c332 (append c333 (append c334 (append c335 (append c336 (append c337 (append c338 (append c339 (by intro i h₁ h₂; omega))))))))))))))

theorem seg340 : ∀ i : ℕ, 340 ≤ i → i ≤ 353 → Goal i :=
  append c340 (append c341 (append c342 (append c343 (append c344 (append c345 (append c346 (append c347 (append c348 (append c349 (append c350 (append c351 (append c352 (append c353 (by intro i h₁ h₂; omega))))))))))))))

theorem seg354 : ∀ i : ℕ, 354 ≤ i → i ≤ 367 → Goal i :=
  append c354 (append c355 (append c356 (append c357 (append c358 (append c359 (append c360 (append c361 (append c362 (append c363 (append c364 (append c365 (append c366 (append c367 (by intro i h₁ h₂; omega))))))))))))))

theorem seg368 : ∀ i : ℕ, 368 ≤ i → i ≤ 381 → Goal i :=
  append c368 (append c369 (append c370 (append c371 (append c372 (append c373 (append c374 (append c375 (append c376 (append c377 (append c378 (append c379 (append c380 (append c381 (by intro i h₁ h₂; omega))))))))))))))

theorem seg382 : ∀ i : ℕ, 382 ≤ i → i ≤ 395 → Goal i :=
  append c382 (append c383 (append c384 (append c385 (append c386 (append c387 (append c388 (append c389 (append c390 (append c391 (append c392 (append c393 (append c394 (append c395 (by intro i h₁ h₂; omega))))))))))))))

theorem seg396 : ∀ i : ℕ, 396 ≤ i → i ≤ 409 → Goal i :=
  append c396 (append c397 (append c398 (append c399 (append c400 (append c401 (append c402 (append c403 (append c404 (append c405 (append c406 (append c407 (append c408 (append c409 (by intro i h₁ h₂; omega))))))))))))))

theorem seg410 : ∀ i : ℕ, 410 ≤ i → i ≤ 423 → Goal i :=
  append c410 (append c411 (append c412 (append c413 (append c414 (append c415 (append c416 (append c417 (append c418 (append c419 (append c420 (append c421 (append c422 (append c423 (by intro i h₁ h₂; omega))))))))))))))

theorem seg424 : ∀ i : ℕ, 424 ≤ i → i ≤ 437 → Goal i :=
  append c424 (append c425 (append c426 (append c427 (append c428 (append c429 (append c430 (append c431 (append c432 (append c433 (append c434 (append c435 (append c436 (append c437 (by intro i h₁ h₂; omega))))))))))))))

theorem seg438 : ∀ i : ℕ, 438 ≤ i → i ≤ 451 → Goal i :=
  append c438 (append c439 (append c440 (append c441 (append c442 (append c443 (append c444 (append c445 (append c446 (append c447 (append c448 (append c449 (append c450 (append c451 (by intro i h₁ h₂; omega))))))))))))))

theorem seg452 : ∀ i : ℕ, 452 ≤ i → i ≤ 465 → Goal i :=
  append c452 (append c453 (append c454 (append c455 (append c456 (append c457 (append c458 (append c459 (append c460 (append c461 (append c462 (append c463 (append c464 (append c465 (by intro i h₁ h₂; omega))))))))))))))

theorem seg466 : ∀ i : ℕ, 466 ≤ i → i ≤ 479 → Goal i :=
  append c466 (append c467 (append c468 (append c469 (append c470 (append c471 (append c472 (append c473 (append c474 (append c475 (append c476 (append c477 (append c478 (append c479 (by intro i h₁ h₂; omega))))))))))))))

theorem seg480 : ∀ i : ℕ, 480 ≤ i → i ≤ 493 → Goal i :=
  append c480 (append c481 (append c482 (append c483 (append c484 (append c485 (append c486 (append c487 (append c488 (append c489 (append c490 (append c491 (append c492 (append c493 (by intro i h₁ h₂; omega))))))))))))))

theorem seg494 : ∀ i : ℕ, 494 ≤ i → i ≤ 507 → Goal i :=
  append c494 (append c495 (append c496 (append c497 (append c498 (append c499 (append c500 (append c501 (append c502 (append c503 (append c504 (append c505 (append c506 (append c507 (by intro i h₁ h₂; omega))))))))))))))

theorem seg508 : ∀ i : ℕ, 508 ≤ i → i ≤ 512 → Goal i :=
  append c508 (append c509 (append c510 (append c511 (append c512 (by intro i h₁ h₂; omega)))))

theorem bounded : ∀ i : ℕ, 4 ≤ i → i ≤ 512 → Goal i := by
  intro i hlo hhi
  by_cases h17 : i ≤ 17
  · exact seg4 i (by omega) h17
  by_cases h31 : i ≤ 31
  · exact seg18 i (by omega) h31
  by_cases h45 : i ≤ 45
  · exact seg32 i (by omega) h45
  by_cases h59 : i ≤ 59
  · exact seg46 i (by omega) h59
  by_cases h73 : i ≤ 73
  · exact seg60 i (by omega) h73
  by_cases h87 : i ≤ 87
  · exact seg74 i (by omega) h87
  by_cases h101 : i ≤ 101
  · exact seg88 i (by omega) h101
  by_cases h115 : i ≤ 115
  · exact seg102 i (by omega) h115
  by_cases h129 : i ≤ 129
  · exact seg116 i (by omega) h129
  by_cases h143 : i ≤ 143
  · exact seg130 i (by omega) h143
  by_cases h157 : i ≤ 157
  · exact seg144 i (by omega) h157
  by_cases h171 : i ≤ 171
  · exact seg158 i (by omega) h171
  by_cases h185 : i ≤ 185
  · exact seg172 i (by omega) h185
  by_cases h199 : i ≤ 199
  · exact seg186 i (by omega) h199
  by_cases h213 : i ≤ 213
  · exact seg200 i (by omega) h213
  by_cases h227 : i ≤ 227
  · exact seg214 i (by omega) h227
  by_cases h241 : i ≤ 241
  · exact seg228 i (by omega) h241
  by_cases h255 : i ≤ 255
  · exact seg242 i (by omega) h255
  by_cases h269 : i ≤ 269
  · exact seg256 i (by omega) h269
  by_cases h283 : i ≤ 283
  · exact seg270 i (by omega) h283
  by_cases h297 : i ≤ 297
  · exact seg284 i (by omega) h297
  by_cases h311 : i ≤ 311
  · exact seg298 i (by omega) h311
  by_cases h325 : i ≤ 325
  · exact seg312 i (by omega) h325
  by_cases h339 : i ≤ 339
  · exact seg326 i (by omega) h339
  by_cases h353 : i ≤ 353
  · exact seg340 i (by omega) h353
  by_cases h367 : i ≤ 367
  · exact seg354 i (by omega) h367
  by_cases h381 : i ≤ 381
  · exact seg368 i (by omega) h381
  by_cases h395 : i ≤ 395
  · exact seg382 i (by omega) h395
  by_cases h409 : i ≤ 409
  · exact seg396 i (by omega) h409
  by_cases h423 : i ≤ 423
  · exact seg410 i (by omega) h423
  by_cases h437 : i ≤ 437
  · exact seg424 i (by omega) h437
  by_cases h451 : i ≤ 451
  · exact seg438 i (by omega) h451
  by_cases h465 : i ≤ 465
  · exact seg452 i (by omega) h465
  by_cases h479 : i ≤ 479
  · exact seg466 i (by omega) h479
  by_cases h493 : i ≤ 493
  · exact seg480 i (by omega) h493
  by_cases h507 : i ≤ 507
  · exact seg494 i (by omega) h507
  exact seg508 i (by omega) hhi

end A343Equality

/-!
# Passing from bounded witnesses to equality of the two minima

The witnesses for any finite interval may be supplied by separate
certificates. The argument does not require the witness to be minimal.
-/

namespace A343Equality

theorem minima_of_bounded {N : ℕ} (hbounded : ∀ i : ℕ, 4 ≤ i → i ≤ N →
    ∃ q : ℕ, q.Prime ∧ (q - 1).divisors.card = 2 ^ i ∧
        q - 1 < Nat.factorial (2 * i + 1)) :
    ∀ n : ℕ, 1 ≤ n → n ≤ N → ∃ p : ℕ,
      IsLeast {q : ℕ | q.Prime ∧ (q - 1).divisors.card = 2 ^ n} p ∧
      IsLeast {m : ℕ | 2 ≤ m ∧ (m - 1).divisors.card = m.divisors.card ^ n} p := by
  classical
  intro n hn hN
  by_cases h4 : 4 ≤ n
  · obtain ⟨q, hq, hcard, hbound⟩ := hbounded n h4 hN
    have he : ∃ r : ℕ, r.Prime ∧ (r - 1).divisors.card = 2 ^ n := ⟨q, hq, hcard⟩
    let p := Nat.find he
    have hp : IsLeast {r : ℕ | r.Prime ∧ (r - 1).divisors.card = 2 ^ n} p :=
      ⟨Nat.find_spec he, fun r hr => Nat.find_min' he hr⟩
    have hpq : p ≤ q := Nat.find_min' he ⟨hq, hcard⟩
    refine ⟨p, hp, OMA.R_oeis_a343087_R1.isLeast_all_of_prime_and_no_composite hp ?_⟩
    intro m hm hnp _ hmp heq
    have hlower := OMA.R_oeis_a343087_R1_H2_R1.composite_factorial_lower_bound hm hnp heq
    omega
  · have hs : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hs with rfl | rfl | rfl
    · exact OMA.R_oeis_a343087_R1.case_n_1
    · exact OMA.R_oeis_a343087_R1.case_n_2
    · exact OMA.R_oeis_a343087_R1.case_n_3

end A343Equality

namespace A343Equality

theorem minima_512 : ∀ n : ℕ, 1 ≤ n → n ≤ 512 → ∃ p : ℕ,
    IsLeast {q : ℕ | q.Prime ∧ (q - 1).divisors.card = 2 ^ n} p ∧
    IsLeast {m : ℕ | 2 ≤ m ∧ (m - 1).divisors.card = m.divisors.card ^ n} p :=
  minima_of_bounded bounded

end A343Equality

theorem OMA.solution : OMA.R_oeis_a343087_R1_H2_R1.H1 := A343Equality.bounded
