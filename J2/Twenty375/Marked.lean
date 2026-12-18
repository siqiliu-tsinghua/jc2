module

public import J2.Twenty375.Lift
public import J2.Twenty375.Split
public import J2.Poles.Nodes
public import J2.Poles.Five
public import J2.GD.Flux.Transport

/-! # Mark every order-nine child by a cubic clearing factor -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v u γ α β x₀ x₁ : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


open scoped Classical

def mark (f : K[X]) := nodes (group f 9)

theorem mark_monic (f : K[X]) : (mark f).Monic := nodes_monic _

theorem mark_order (f : K[X]) (z : K) :
    (mark f).rootMultiplicity z = if f.rootMultiplicity z = 9 then 1 else 0 := by
  simp only [mark,nodes_order,mem_group (by decide : 0 < 9)]

structure Lift (P Q R : Plane K) (f : K[X]) : Prop where
  head : border R = mark f^3*f
  bound : Bound (axis 0) R 6
  side : Bound (dir (-1) 1) R (↑(20+3*(mark f).natDegree:ℕ))
  square : x K^7 ∣ vertical (mark f)^6*P-R^2
  division : x K^7 ∣ vertical (mark f)^3*Q-P*R
  at_site : ∀ z, f.rootMultiplicity z = 9 → Bound (inward 1 2) (center z R) (-12)

theorem gap (h : x K^22 ∣ CommonRow.correction 5 P Q a b) : x K^20 ∣ Q^2-P^3 := by
  have h₁ := (pow_dvd_pow _ (show 20 ≤ 22 by decide)).trans h
  have h₂ := dvd_sub h₁ (dvd_mul_of_dvd_right
    (pow_dvd_pow (x K) (show 20 ≤ 5*6 by decide)) (MvPolynomial.C b))
  rw [CommonRow.correction,add_sub_cancel_right] at h₂
  have h₃ := dvd_sub h₂
    (dvd_mul_of_dvd_left (dvd_mul_left (x K^(5*4)) (MvPolynomial.C a)) P)
  rwa [add_sub_cancel_right] at h₃

namespace Next
variable [CharZero K] [IsAlgClosed K] (h : Next P Q f J)
include h

theorem tie (hz : f.rootMultiplicity z = 9) : Tie (center z P) (center z Q) 2 3 9 1 2 := by
  have g := h.chart hz (by decide)
  obtain ⟨_,_,path,_,t⟩ := g.forced (a := 1) (b := 2) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial g (by decide)
  exact t

omit [CharZero K] in
theorem number : 1 ≤ (mark f).natDegree ∧ (mark f).natDegree ≤ 2 := by
  obtain ⟨z,hz⟩ := h.some
  obtain ⟨M,hM,he,_⟩ := group_factor h.monic (by decide : 0 < 9)
  have hd := congrArg natDegree he
  rw [natDegree_mul (pow_ne_zero _ (nodes_monic _).ne_zero) hM.ne_zero,
    natDegree_pow,h.degree] at hd
  have hp := order_le_degree (mark f) z
  rw [mark_order,hz,ite_eq_left rfl] at hp
  exact ⟨hp,by unfold mark; omega⟩

theorem marked : Marked (vertical (mark f)^6*P) (vertical (mark f)^9*Q)
    (mark f^3*f) (20+3*(mark f).natDegree) := by
  have hm := (mark_monic f).ne_zero
  have hn := mul_ne_zero (pow_ne_zero 3 hm) h.monic.ne_zero
  refine ⟨hn,by rw [natDegree_mul (pow_ne_zero _ hm) h.monic.ne_zero,natDegree_pow,h.degree,add_comm],
    ?_,?_,?_,?_,?_⟩
  · rw [map_mul,map_pow,border_vertical,h.first,mul_pow,← pow_mul]
  · rw [map_mul,map_pow,border_vertical,h.second,mul_pow,← pow_mul]
  · exact ((((vbound _).2.pow 6).mul h.side)).mono (by omega)
  · obtain ⟨a,b,hc⟩ := h.corrected
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,show 9*2 = 6*3 by rfl,← mul_sub]
    exact dvd_mul_of_dvd_right (gap hc) _
  intro z hz
  rw [rootMultiplicity_mul hn,order_pow hm,mark_order] at hz ⊢
  have ho : f.rootMultiplicity z = 9 := by
    split at hz
    · assumption
    have := h.orders z
    omega
  refine ⟨by simp [ho],?_⟩
  have hu : Bound (inward 1 2) (center z (vertical (mark f))) (-1) := by
    have he := nodes_split ((mem_group (by decide : 0 < 9)).mpr ho)
    rw [mark,he,map_mul,map_sub,vertical_X,vertical_C,map_mul,center,map_sub,subst_y,
      subst_C,add_sub_cancel_right]
    have hv : Bound (inward 1 2)
        (subst (x K) (y K+MvPolynomial.C z) (vertical (nodes ((group f 9).erase z)))) 0 := by
      intro e _
      rw [wt_inward]; omega
    exact (bound_y _ _).mul hv
  rw [map_mul,map_pow]
  exact (hu.pow _).mul (h.tie ho).first

theorem lift : ∃ R, Lift P Q R f := by
  obtain ⟨R,hr,hx,hy,he,hd,hb⟩ := h.marked.result
  refine ⟨R,hr,hx,hy,he,?_,?_⟩
  · apply x_pow_cancel (P := vertical (mark f)^6)
    · rw [map_pow,border_vertical]; exact pow_ne_zero _ (mark_monic f).ne_zero
    rw [mul_sub,← mul_assoc,← pow_add,← mul_assoc]
    exact hd
  intro z hz
  apply hb
  rw [rootMultiplicity_mul h.marked.nz,order_pow (mark_monic f).ne_zero,mark_order,hz]
  decide

end Next

end J2.Twenty375
