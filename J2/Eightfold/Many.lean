module

public import J2.Eightfold.Square
public import J2.Eightfold.Obstruction
public import J2.Cover.Orbit
public import J2.Poles.Translate

/-! # Applying the shared square obstruction to a column with several eightfold roots -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial Residue NinetyNine.Eight Double.Cubic

variable {K : Type*} [Field K]

structure Many (B γ : ℕ) (P Q R : Plane K) (f : Polynomial K) (J : K) : Prop extends
    Poles.Data 2 3 3 2 B γ P Q R f J where
  origin : f.rootMultiplicity 0 = 8
  orders : ∀ z : K, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8

namespace Many

variable {f : Polynomial K} {F : Family K}
  {P Q R : Plane K} {B γ : ℕ} {J : K} (h : Many B γ P Q R f J)
include h

theorem family :
    ∃ F : Family K, f = X^8*F.poly ∧
      F.step = P.totalDegree + Q.totalDegree + (1+5*F.poly.natDegree)*3 := by
  obtain ⟨M,hh,hn⟩ := order_factor h.monic.ne_zero 0
  rw [h.origin,map_zero,sub_zero] at hh
  exact ⟨⟨M,P.totalDegree+Q.totalDegree+(1+5*M.natDegree)*3,hn⟩,hh,rfl⟩

variable [CharZero K] [IsAlgClosed K]

theorem positions {U S T L : Plane K} {G : Polynomial K} {c : K} (hF : f = X^8*F.poly)
    (hu : Scaled (revX 6 P) U 2 F) (hp : Bound (axis 0) P 6) (hb : Base S T L)
    (hx : subst (x K) (y K+along G) (S^2+MvPolynomial.C (2:K)*T) =
      U+MvPolynomial.C c*along (s F)^2) : Light.Positions F (slice S 1) := by
  intro z hz
  have hn := F.nonzero hz
  have ho : f.rootMultiplicity z = F.poly.rootMultiplicity z := by
    rw [hF,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) F.ne),
      rootMultiplicity_eq_zero (by simp [IsRoot,hn]),zero_add]
  rcases h.orders z with h₁|h₈
  · have := (rootMultiplicity_pos F.ne).mpr hz
    left
    omega
  have ht := tie (h.chart h₈ (by decide))
  exact .inr ⟨ho ▸ h₈,Light.second_center hu hp (by simpa using ht.first) (ho ▸ h₈) hb hx⟩

theorem square (hp : Bound (axis 0) P 6) (hq : Bound (axis 0) Q 9) :
    ∃ H M, Square f H M := by
  obtain ⟨F,hF,hstep⟩ := h.family
  have ht := tie (h.at_zero h.origin (by decide))
  have h₁ := arbitrary_block (F := F) (e := 2) hp (by simpa using ht.first)
    (h.first.trans (by rw [hF])) (by omega)
  have h₂ := arbitrary_block (F := F) (e := 3) hq (by simpa using ht.second)
    (h.second.trans (by rw [hF])) (by omega)
  have hj := revX_jac (J := J) h.equation hp hq
  obtain ⟨_,_,hu,hv⟩ := scaled_pair h₁ h₂ hj
  obtain ⟨S,T,L,G,hb,c,h₀⟩ := small_lift hu hv hj
  have hpos := h.positions hF hu hp hb.toBase h₀
  obtain ⟨h₂,h₁,he⟩ := hb.compare
  have hn : slice T 2 ≠ 0 := by
    intro hz
    simp [hz,ode,h.jn,F.ne] at he
  obtain ⟨d,hs⟩ := hb.fourth_power h₂ h₁
  obtain ⟨t,hv,ht,hw,hr⟩ := factor hn h₂ h₁
  rw [hv,← mul_assoc (slice T 2^2),← pow_succ] at he
  obtain ⟨W,M,hw⟩ := hpos.square h.jn he (Light.recovered hb.toBase hu h₀ hv hw) ht hr hs
  rw [hF]
  exact ⟨_,_,hw⟩

theorem impossible_small (hd : 8 < B) (hu : B < 20) (hs : ¬ 8 ∣ B)
    (hp : Bound (axis 0) P 6) (hq : Bound (axis 0) Q 9) : False := by
  by_cases hl : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1
  · have hc : Column P Q f J := ⟨h.monic,h.degree.symm ▸ hd,h.origin,hl,
      h.first,h.second,h.jn,h.equation⟩
    exact hc.impossible hp hq
  push Not at hl
  obtain ⟨z,hz,ho⟩ := hl
  obtain ⟨H,M,hf⟩ := h.square hp hq
  have hd' := hf.degree
  rw [h.degree] at hd'
  have hm : 0 < M.natDegree := by omega
  have := hf.lower hm
  have h₁ := hf.order 0
  have h₂ := hf.order z
  have h₃ := hf.orders z
  have h₄ := hf.orders 0
  have h₅ := h.origin
  have h₆ := Cover.two_orders hf.heavy hz
  omega

end Many
end J2.Eightfold
