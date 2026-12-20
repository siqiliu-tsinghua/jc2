module

public import J2.Fourteen392.SevenLong
public import J2.Fourteen392.Fixed

/-! # 七点情形与角方程的矛盾 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good Orbit360

open scoped Classical

variable {K : Type*} [Field K] {F G : K[X]} {z : K}

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
variable [CharP K 29] {ι : Type*} {S : Finset ι} {Y v : ι → K} {k : ℕ}

open ClockReduction FivePairs Seven

theorem Support.knownSeven (h : Support 7 5 F G) :
    KnownSeven (F.coeff 6) (F.coeff 5) (F.coeff 4) (F.coeff 3)
      (F.coeff 2) (F.coeff 1) (F.coeff 0) 1 (G.coeff 3) (G.coeff 2) (G.coeff 1) (G.coeff 0) := by
  have hh := h.rowsSeven.solve
  rcases h.scale with h1|h0
  · change G.coeff 4 = 1 at h1
    rwa [h1] at hh
  change G.coeff 4 = 0 at h0
  rw [h0] at hh
  exact (nonflat hh h.ng).elim

omit [CharP K 29] in
theorem known_root {b c d e : K} (hm : F.Monic) (hd : F.natDegree = 7)
    (h : KnownSeven (F.coeff 6) (F.coeff 5) (F.coeff 4) (F.coeff 3)
      (F.coeff 2) (F.coeff 1) (F.coeff 0) 1 b c d e) (hz : F.eval z = 0) :
    Check.eval (point b c d e z) rootEq = 0 := by
  have ht := hm.coeff_natDegree
  rw [hd] at ht
  rw [eval_eq_sum_range' (show F.natDegree < 8 by omega)] at hz
  norm_num [Finset.sum_range_succ,ht] at hz
  apply root_eq h
  linear_combination hz

theorem seven_rows {f1 f2 f3 f4 f5 f6 f7 b c d e : K}
    (h : KnownSeven f1 f2 f3 f4 f5 f6 f7 1 b c d e) (he : e ≠ 0) (y : K) :
    Check.Zeroes (point b c d e y) list37 := by
  have hn : Check.value (point b c d e y) 7 ≠ 0 := by
    rw [Check.value_prime _ (by decide : Nat.Prime 7)]
    exact he
  exact Seven.span (sat19 hn (sat6 hn (base_data y h)))

omit [CharP K 29] in
theorem move1 {b c d e z : K} (h : Check.eval (point b c d e 0) (Check.Packed.unpack 11 fac1) = 0) :
    Check.eval (point b c d e z) (Check.Packed.unpack 11 fac1) = 0 := by
  rw [show Check.Packed.unpack 11 fac1 = [(2^0,13),(2^1,1)] by decide +kernel] at *
  simp only [Check.eval,Check.value_pow,Check.value_prime _ (by decide : Nat.Prime 2)] at *
  exact h

omit [CharP K 29] in
theorem move6 {b c d e z : K} (h : Check.eval (point b c d e 0) (Check.Packed.unpack 11 fac6) = 0) :
    Check.eval (point b c d e z) (Check.Packed.unpack 11 fac6) = 0 := by
  rw [show Check.Packed.unpack 11 fac6 = [(2^0,27),(2^1,5),(2^2,28),(2^3,15),(2^4,20),(2^6,1)] by decide +kernel] at *
  simp only [Check.eval,Check.value_pow,Check.value_prime _ (by decide : Nat.Prime 2)] at *
  exact h

omit [CharP K 29] in
theorem move7 {b c d e z : K} (h : Check.eval (point b c d e 0) (Check.Packed.unpack 11 fac7) = 0) :
    Check.eval (point b c d e z) (Check.Packed.unpack 11 fac7) = 0 := by
  rw [show Check.Packed.unpack 11 fac7 = [(2^0,16),(2^1,16),(2^2,12),(2^3,8),(2^4,22),(2^5,13),(2^6,3),(2^7,1)] by decide +kernel] at *
  simp only [Check.eval,Check.value_pow,Check.value_prime _ (by decide : Nat.Prime 2)] at *
  exact h

omit [CharP K 29] in
theorem move10 {b c d e z : K} (h : Check.eval (point b c d e 0) (Check.Packed.unpack 11 fac10) = 0) :
    Check.eval (point b c d e z) (Check.Packed.unpack 11 fac10) = 0 := by
  rw [show Check.Packed.unpack 11 fac10 = [(2^0,19),(2^1,4),(2^2,15),(2^3,12),(2^4,26),(2^5,21),(2^6,9),(2^7,13),(2^8,4),(2^9,28),(2^10,1)] by decide +kernel] at *
  simp only [Check.eval,Check.value_pow,Check.value_prime _ (by decide : Nat.Prime 2)] at *
  exact h

set_option maxHeartbeats 2000000 in
theorem noSeven (h : Support 7 5 (sites S Y) G)
    (hv : ∀ i ∈ S, v i^3 = bary S Y i^4)
    (hc : Quartic (2*(∑ i ∈ S, v i)^3)) : False := by
  have hs := seven_rows h.knownSeven h.ng
  have hr (i : ι) (hi : i ∈ S) :=
    known_root h.left h.df h.knownSeven (sites_eval Y hi)
  rcases Seven.split (hs 0) with hq|hq|hq|hq
  · refine avoid_sites (k:=6) hc hv (by decide) (by decide) fun i hi => ?_
    have ht := roots1 (hs (Y i)) (hr i hi) (move1 hq)
    rw [Check.value_prime _ (by decide : Nat.Prime 11)] at ht
    exact ht
  · refine avoid_sites (k:=18) hc hv (by decide) (by decide) fun i hi => ?_
    have ht := roots6 (hs (Y i)) (hr i hi) (move6 hq)
    rw [Check.value_prime _ (by decide : Nat.Prime 11)] at ht
    exact ht
  · refine avoid_sites (k:=42) hc hv (by decide) (by decide) fun i hi => ?_
    have ht := roots7 (hs (Y i)) (hr i hi) (move7 hq)
    rw [Check.value_prime _ (by decide : Nat.Prime 11)] at ht
    exact ht
  · refine avoid_sites (k:=50) hc hv (by decide) (by decide) fun i hi => ?_
    have ht := roots10 (hs (Y i)) (hr i hi) (move10 hq)
    rw [Check.value_prime _ (by decide : Nat.Prime 11)] at ht
    exact ht

end J2.Fourteen392
