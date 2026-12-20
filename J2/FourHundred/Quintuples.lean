module

public import J2.FourHundred.Table
public import J2.RatioMoment.Heavy
public import J2.Sixteen380.Third

/-! # The three quintuple places on the horizontal branch of mass sixty -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles MomentOrder GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open scoped Classical

theorem track20 (g : Routed P Q H z 4 5 64 16 60 16 4 1 4 3 5 ⟨60,4,[]⟩) : False := by
  obtain ⟨U,V,f,J,x,h⟩ := RatioMoment.input g.toBranch g.centered
    (by decide) (by decide) rfl (n := 1) (p := 1) (e := 8) rfl
    (by decide) (by decide) (l := 1) (by decide) (by decide) (by decide +kernel)
  have hq {n i : ℕ} (hc : (group f 5).card ≤ n) (hi : i ≤ 6)
      (hb : budget 4 5 4 16 5 1 1 3 4 n i 256 = true) :
      Quiet (U^1) (V^1) 256 i :=
    h.quiet (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide : Nat.Coprime 3 4) rfl hc
      (by omega) (by decide) (by omega) hb
  have hc : (group f 5).card = 3 := by
    have := h.count
    by_contra hn
    have hv := hq (n := 2) (by omega) (i := 6) le_rfl (by decide +kernel)
    obtain ⟨A,B,T,y,t,hd,h₀,hdiv⟩ := h.read hv (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide : Nat.Coprime 3 4) rfl
      (d := 1) rfl (by decide) (w := 2) rfl (by decide)
    obtain ⟨_,_,ht⟩ := t.compress (by norm_num [h.jn])
      (by decide) (by decide) (by decide) (q := 11) rfl
    rw [pow_one,pow_one] at hdiv
    exact TwoEighty.second_nonzero ht (a := 1) one_ne_zero hd h₀ (by simpa)
  have he : (nodes (group f 5)^2).natDegree = 6 := by rw [natDegree_pow,nodes_degree,hc]
  have hs (j : ℕ) (hj : j < 6) : Quiet (U^1) (V^1) 256 j := by
    apply hq hc.le (by omega)
    interval_cases j <;> decide +kernel
  apply Sixteen380.Five.exclude_of_test h.toFace h.masses hc
  simpa only [pow_one] using h.window.test (by decide : 6 < 256) hs he.le (by decide)

end J2.FourHundred
