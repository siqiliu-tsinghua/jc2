module

public import J2.Six56.Jet
public import J2.MomentOrder.Ceiling
public import J2.MomentOrder.Shallow
public import J2.Path.Covered

/-! # A single degree-six test for the double cover of a sextuple -/

@[expose] public section
noncomputable section
namespace J2.Six56
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H G : Plane K} {f : K[X]} {J z t w : K} {i j : ℕ}

def weight (z : K) (j : ℕ) : K[X] := (X^2-C (z^2))^(j/2)*X^(j%2)

omit [CharZero K] [IsAlgClosed K] in
theorem weight_monic (z : K) (j : ℕ) : (weight z j).Monic :=
  ((monic_X_pow_sub_C (z^2) (by decide : 2 ≠ 0)).pow _).mul (monic_X_pow _)

omit [CharZero K] [IsAlgClosed K] in
theorem degree (z : K) (j : ℕ) : (weight z j).natDegree = j := by
  have hm := monic_X_pow_sub_C (z^2) (by decide : 2 ≠ 0)
  rw [weight,(hm.pow _).natDegree_mul (monic_X_pow _),natDegree_pow,
    natDegree_X_pow_sub_C,natDegree_X_pow]
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem factor (e : t^2 = z^2) (j : ℕ) :
    weight z j = (X-C t)^(j/2)*((X+C t)^(j/2)*X^(j%2)) := by
  rw [weight,← e,map_pow,← mul_assoc,← mul_pow]
  ring

theorem simple (h : Face 5 6 5 3 15 P Q f J) (hi : i ≤ 8)
    (hv : Value (center t P) (center t (G*Q)) (5*1) 128 i w) : w = 0 := by
  obtain ⟨_,_,hp,hq,hr⟩ := hv
  by_contra hn
  have := hp.power_weight (by decide) hq (by omega : i+2*(5*5) < 128)
    (hr.trans_ne hn) ((h.source.multiple G).centered t) (by decide)
  omega

theorem early (h : Face 5 6 5 3 15 P Q f J)
    (ho : ∀ t, t^2 = z^2 → f.rootMultiplicity t = 6)
    (hb : ∀ t, t^2 ≠ z^2 → f.rootMultiplicity t ≤ 1)
    (hj : j < 6) (hi : i*75+25*75 ≤ 30*75+(j+1)*25)
    (hw : AtIndex P (vertical (weight z j)*Q) (5*15) 128 i w) : w = 0 := by
  obtain ⟨a,he,ha⟩ := hw.root_sum (c := 1) (by rw [map_one,one_mul,h.first])
    one_ne_zero h.monic h.degree (by decide) (by decide) (by omega)
  rw [← he]
  refine Finset.sum_eq_zero fun t hm => ?_
  have hp := (GD.root_mem h.monic.ne_zero).mp hm
  have ht := ha t ((rootMultiplicity_pos h.monic.ne_zero).mp hp)
  by_cases e : t^2 = z^2
  · have hk := ho t e
    rw [hk] at ht
    exact MomentOrder.early (h.chart hk (by decide)) (a := 4) (b := 5)
      (by decide +kernel) (by decide) rfl (by decide) ⟨_,factor e j⟩
      (by interval_cases j <;> norm_num at hi ⊢ <;> omega) (by omega) ht
  rw [show f.rootMultiplicity t = 1 by have := hb t e; omega] at ht
  exact simple h (by omega) ht

theorem top (h : Data 5 6 5 3 15 7 P Q R f J)
    (ho : ∀ t, t^2 = z^2 → f.rootMultiplicity t = 6)
    (hb : ∀ t, t^2 ≠ z^2 → f.rootMultiplicity t ≤ 1) :
    AtIndex P (vertical (weight z 6)*Q) 75 128 8 0 := by
  refine MomentOrder.top_test h.table (by decide) (by decide) h.toFace.source (by decide)
    (E' := 500) (F' := 600) rfl rfl (by decide) (degree _ _) (weight_monic _ _)
    (by decide) ?_
  intro p hp i hi
  exact ⟨weight z p,weight_monic _ _,degree _ _,fun v => early h.toFace ho hb hp hi⟩

omit [CharZero K] [IsAlgClosed K] in
theorem character (h : Cover.Character 5 2 30 Q) (z : K) :
    Cover.Character 5 2 30 (vertical (weight z 6)*Q) := by
  intro t ht
  have hw : subst (MvPolynomial.C t*x K) (MvPolynomial.C (t^5)*y K)
      (vertical (weight z 6)) = vertical (weight z 6) := by
    have hu : (t^5)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul,ht,one_pow]
    have hv : ((MvPolynomial.C t : Plane K)^5)^2 = 1 := by
      rw [← map_pow,← map_pow,hu,map_one]
    simp only [weight,map_pow,map_sub,vertical_X,vertical_C,subst_y,subst_C,
      show 6%2 = 0 from rfl,pow_zero,mul_one,mul_pow,hv,one_mul]
  rw [dilate,map_mul,hw,mul_left_comm,← dilate,h t ht]

theorem local_zero (h : Data 5 6 5 3 15 7 P Q R f J) (hx : z ≠ 0)
    (ho : ∀ t, t^2 = z^2 → f.rootMultiplicity t = 6)
    (hb : ∀ t, t^2 ≠ z^2 → f.rootMultiplicity t ≤ 1) (hz : f.IsRoot 0)
    (hp : Cover.Character 5 2 25 P) (hq : Cover.Character 5 2 30 Q) :
    Vanishes (center z P) (center z (vertical (weight z 6)*Q)) 30 128 8 := by
  obtain ⟨B,W,hw,he⟩ := top h ho hb
  have hu := hw.border_of_degree (by decide) (h.monic.pow 5) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  refine Cover.orbit_zero (r := 5) (m := 15) hw hu h.monic h.degree hz (by decide)
    hp (character hq _) (by decide) (a := 1) (by decide) (by decide)
    (by decide) (by decide) hx (ho _ rfl) ho ?_ he
  intro t ht hn
  rw [show f.rootMultiplicity t = 1 by have := hb t hn; omega]
  exact fun _ hv => simple h.toFace le_rfl hv

theorem impossible (g : Branch P Q H z 50 5 6 35 15 5 2 5 3 6) : False := by
  obtain ⟨U,V,R,J,h,hp,hq⟩ := Cover.full g (γ := 7) rfl rfl
  obtain ⟨t,ht,ho,hb⟩ := g.orbit_bound (l := 1) (by decide) (by decide +kernel)
  have hz := (rootMultiplicity_pos h.monic.ne_zero).mp (Cover.positive_zero g).1
  have hv := local_zero h ht ho hb hz hp hq
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero t
  rw [ho _ rfl] at hG
  have hg : ((X+C t)^(6/2)*X^(6%2)).eval t ≠ 0 := by
    simp [show t+t ≠ 0 by rw [← two_mul]; exact mul_ne_zero (by norm_num) ht]
  obtain ⟨A,B,S,he,hd,hr,hs⟩ := MomentOrder.leading
    (h.toFace.chart (ho t rfl) (by decide)) h.first h.second (h.toFace.centered t)
    (a := 4) (b := 5) (l := 1) (by decide +kernel) (by decide) rfl (by decide) rfl (by decide)
    (factor (z := t) rfl 6) hg rfl (by decide) hG hv
  exact residue he (by norm_num [h.jn]) hd hs hr

end J2.Six56
