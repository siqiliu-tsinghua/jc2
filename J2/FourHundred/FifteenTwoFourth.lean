module

public import J2.FourHundred.FifteenTwoSplit
public import J2.FourHundred.FifteenTwoSum

/-! # Transport of the order-twenty-three obstruction through the 5/4 split -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo
open QuarticOrbit
open Polynomial Residue Poles Cluster
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

namespace Fourth

theorem low (h : Fourth P Q U V f L) (hi : i < 6)
    (hv : AtIndex ((innerP U)^2) (G*innerQ V) 60 128 i v) : v = 0 := by
  obtain ⟨W,hs,hw⟩ := h.sheet.sum (by omega) hv
  rw [← hs]
  refine Finset.sum_eq_zero fun t ht => ?_
  have hr := (mem_roots h.sheet.monic.ne_zero).mp (Multiset.mem_toFinset.mp ht)
  have he := h.order hr
  have g := hw t hr
  rw [he,map_mul] at g
  exact early (h.sheet.chart t he (by decide)) hi g

theorem before (h : Fourth P Q U V f L) (hi : i < 22)
    (hv : Value (P^2) (G*Q) 60 512 i v) : v = 0 := by
  obtain ⟨G',hv'⟩ := shift_weight h.path (by decide) hv
  by_contra hn
  obtain ⟨j,W,hj,hw⟩ := through h.tie (by decide) hv' hn (m:=128) (by decide)
  exact hn (h.low (by omega) hw)

omit [CharZero K] [IsAlgClosed K] in
theorem child (h : Fourth P Q U V f L) (hv : Value (U^2) (y K^p*V) 60 512 i v)
    (hp : p ≤ 10) (hj : j+80+5*p = 4*i) :
    AtIndex ((innerP U)^2) (y K^p*innerQ V) 60 128 j v := by
  have u : Value (U^2) (y K^p*V^1) (2*(2*15)) 512 i v := by rwa [pow_one V]
  have t := h.tie
  have g := u.weighted_child (j:=j) (M:=128) (by decide) t.ap t.bp
    (t.first.inward_power 2) t.second (by omega) (by omega)
  rw [t.first.focus_power,pow_one] at g
  exact g

theorem high (h : Fourth P Q U V f L) (h₀ : Before (P^2) Q 60 512 i 10)
    (hi : 22 ≤ i) (hn : i ≤ 23) (hl : i < 22+p) (hp : p ≤ 10)
    (hv : Value (P^2) (y K^p*Q) 60 512 i v) : v = 0 := by
  have u := h₀.along (by omega) (by omega) (by decide) h.path hp le_rfl hv
  by_cases e : 4*i < 80+5*p
  · have t := h.tie
    exact lower (by decide) t.ap t.bp (t.first.inward_power 2) t.second
      (p:=p) (G:=1) (by rwa [mul_one]) (by omega) (by omega)
  exact h.low (i:=4*i-(80+5*p)) (by omega) (h.child u hp (by omega))

theorem last (h : Fourth P Q U V f L) (h₀ : Before (P^2) Q 60 512 23 10)
    (hv : Value (P^2) (y K^1*Q) 60 512 23 0) : False := by
  have u := h₀.along (by decide) (by decide) (by decide) h.path (by decide) le_rfl hv
  exact h.nonzero (by simpa only [pow_one] using h.child (j:=7) u (by decide) (by decide))

end Fourth

end J2.FourHundred.FifteenTwo
