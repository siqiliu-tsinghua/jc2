module

public import J2.TwoFiftyFive.Nine.Descent
public import J2.TwoFiftyTwo.Twenty.Clear

/-! # Cancellation through the ninth relative layer at all seven simple poles -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R T U : Plane K} {f g D : Polynomial K} {a J : K}
    {e i j m n : ℕ}
open TwoHundred.Seven (light)
open TwoTen.Ten (cross)

def angle (D : Polynomial K) (a : K) :=
  y K^2 + C (D.coeff 1)*x K*y K + C (D.coeff 0)*x K^2 - C (a^2)

theorem angle_pull (D : Polynomial K) (a : K) :
    pull (angle D a) = lift D (y K-C (a^2)) := by
  simp only [pull,lift,angle,delta,map_sub,map_add,map_mul,map_pow,subst_x,subst_y,subst_C]
  ring

theorem angle_bound {z : K} (D : Polynomial K) (hz : z^2 = a^2) :
    Bound (inward 1 2) (center z (angle D a)) (-1) := by
  have he : center z (angle D a) =
      y K*(y K+2*C z)+x K*(C (D.coeff 1)*(y K+C z)+C (D.coeff 0)*x K) := by
    simp only [angle,center,map_sub,map_add,map_mul,map_pow,subst_y,subst_x,subst_C,← hz]
    ring
  rw [he]
  exact ((bound_y _ _).mul (nonpos _ 1 2)).add (((bound_x _ _).mul
    (nonpos _ 1 2)).mono (by decide))

variable [CharZero K] [IsAlgClosed K] (h : OrbitData P Q f a J)
include h

theorem OrbitData.old_quiet (hj : j ≤ 3) (D : Polynomial K)
    (hb : Moment.Prepared P R T U 50 64) :
    Moment.Quiet R (T*(angle D a^(3+2*j)*Q)) 50 (7+j) := by
  intro W L' hr i hi
  by_contra hn
  rw [mul_left_comm W T] at hr hn
  have ht := hb.piece hr
  obtain ⟨z,n,B,L,hk,_,he,hp,hB,hn'⟩ := ht.pole (by decide) (by omega : i < 64) hn
  rw [h.first,order_pow h.monic.ne_zero] at he
  by_cases hz : z^2 = a^2
  · have ho : f.rootMultiplicity z = 9 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with rfl|rfl
      · exact h.plus
      exact h.minus
    have g := h.chart ho (by decide)
    obtain ⟨_,_,path,_,t⟩ := g.forced (a := 1) (b := 2) (by decide +kernel) (by decide) rfl
    obtain ⟨rfl,rfl⟩ := path.trivial g (by decide)
    rw [ho] at he
    subst n
    apply hn'
    have hq : Bound (inward 1 2) (center z (W*(angle D a^(3+2*j)*Q)))
        (-↑(30+2*j:ℕ)) := by
      rw [map_mul,map_mul,map_pow]
      exact ((nonpos _ 1 2).mul (((angle_bound D hz).pow _).mul t.second)).mono (by omega)
    exact TwoFiftyTwo.Twenty.below (a := 1) (b := 2) (d := 30+2*j)
      (i := i) (N := 64) ⟨_,_,hp,hB,rfl⟩ (by decide) (by decide) (by decide)
      t.first hq (by omega) (by omega)
  have hl := h.light z (fun e => hz (by rw [e])) (fun e => hz (by rw [e,neg_sq]))
  rw [← mul_assoc] at hp
  have hq := (h.source.multiple (W*angle D a^(3+2*j))).centered z
  have h₁ : n = 2 := by omega
  rw [h₁] at hp hB hn'
  have hw := hp.power_weight (by decide) hB (by omega) hn' hq (by decide)
  omega

theorem OrbitData.old_clear (hj : j ≤ 3) (D : Polynomial K) :
    ∃ W, x K^(7+j) ∣ angle D a^(3+2*j)*Q-P*W := by
  obtain ⟨B,S,V,hb⟩ := Moment.preparation
    (show (border P).Monic by rw [h.first]; exact h.monic.pow _)
    (show (border P).natDegree = 50 by rw [h.first,Polynomial.natDegree_pow,h.degree])
    (by decide) (by decide : 0 < 64)
  obtain ⟨W,_,hw⟩ := hb.clear (by decide) (by omega) (h.old_quiet hj D hb)
  exact ⟨W,hw⟩

end J2.TwoFiftyFive.Nine
