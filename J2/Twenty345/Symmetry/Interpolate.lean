module

public import J2.Twenty345.Symmetry.Encode
public import J2.Twenty345.Link

/-! # Interpolation of the complementary factors at the five triple roots -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Symmetry
open Polynomial ClockReduction TwoFiftyFive.Triple Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K]
    {s : Finset K} {m : K → ℕ} {c v j s₀ u p q b k h : K} {f A U : K[X]}

namespace Interpolate

omit [CharZero K] in
theorem bounded {T W H : K[X]} {n : ℕ} (hT : T.natDegree = 5)
    (hW : W.natDegree = n+5) (hH : H.natDegree = n+5) (he : T ∣ W-H) :
    ∃ D, D.natDegree ≤ n ∧ W = H+D*T := by
  obtain ⟨D,hd⟩ := he
  refine ⟨D,?_,by rw [mul_comm,← hd];ring⟩
  by_cases hz : D = 0
  · simp [hz]
  have ht := natDegree_sub_le W H
  rw [hd,natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0 < T.natDegree)) hz,
    hT,hW,hH] at ht
  omega

omit [CharZero K] in
theorem transport {W H P : K[X]} {z a : K} (g : Link f s m j c A U v)
    (hT : (nodes (group f 3)).comp (X+C z) = W) (ha : a ≠ 0)
    (he : ∀ i ∈ fibre s m 3, H.eval i = a*(P.eval i)) :
    W ∣ C a⁻¹*H.comp (X+C z)-P.comp (X+C z) := by
  have ht : part s id m 3 ∣ C a⁻¹*H-P := by
    apply sites_dvd (fun i _ j _ hij => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hij))
    intro i hi
    rw [id_eq,eval_sub,eval_mul,eval_C,he i hi,← mul_assoc,inv_mul_cancel₀ ha,one_mul,sub_self]
  rw [g.triples] at ht
  obtain ⟨D,hD⟩ := ht
  refine ⟨D.comp (X+C z),?_⟩
  rw [← hT,← mul_comp,← hD,sub_comp,mul_comp,C_comp]

theorem scales (g : Link f s m j c A U v)
    (hT : (nodes (group f 3)).comp (X+C (s₀+u)) = F u p q b)
    (hA : A = C k*(X-C (s₀+u))) (hU : U = C h*(X-C (s₀-u))) :
    ∃ a d : K, a ≠ 0 ∧ d ≠ 0 ∧
      F u p q b ∣ C a*(part s id m 1).comp (X+C (s₀+u)) - X^3*(X+C (2*u))^2 ∧
      F u p q b ∣ C d*(part s id m 0).comp (X+C (s₀+u)) - X^5*(X+C (2*u)) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp
    (show 0 < num s m 3 from lt_of_lt_of_le (by decide) g.triple)
  have hk : k ≠ 0 := by
    intro he
    exact g.a_ne hi (by simp [hA,he])
  have hh : h ≠ 0 := by
    intro he
    exact (g.at_triple hi).1 (by simp [hU,he])
  let Y := X-C (s₀+u)
  let Z := X-C (s₀-u)
  let a := 49*c/(j^2*v^2)*k^3*h^2
  let d := k^5*h/v
  have ha : a ≠ 0 := by simp [a,hk,hh,g.constant,g.source,g.scale]
  have hd : d ≠ 0 := by simp [d,hk,hh,g.scale]
  have he (z) (hz : z ∈ fibre s m 3) :
      (part s id m 1).eval z = a*((Y^3*Z^2).eval z) := by
    rw [g.single hz,hA,hU]
    simp only [eval_mul,eval_pow,eval_C]
    unfold a Y Z
    ring
  have he' (z) (hz : z ∈ fibre s m 3) :
      (part s id m 0).eval z = d*((Y^5*Z).eval z) := by
    unfold d
    rw [div_mul_eq_mul_div,eq_div_iff g.scale,mul_comm _ v,← g.eqn z hz,hA,hU]
    simp only [eval_mul,eval_pow,eval_C]
    unfold Y Z
    ring
  have hY : Y.comp (X+C (s₀+u)) = X := by simp [Y]
  have hZ : Z.comp (X+C (s₀+u)) = X+C (2*u) := by
    simp only [Z,sub_comp,X_comp,C_comp,map_add,map_sub,map_mul,map_ofNat]
    ring
  refine ⟨a⁻¹,d⁻¹,inv_ne_zero ha,inv_ne_zero hd,?_,?_⟩
  · simpa only [mul_comp,pow_comp,hY,hZ] using transport g hT ha he
  · simpa only [mul_comp,pow_comp,hY,hZ] using transport g hT hd he'

end Interpolate
end J2.Twenty345.Symmetry
