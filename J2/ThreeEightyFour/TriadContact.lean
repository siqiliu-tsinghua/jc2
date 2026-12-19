module

public import J2.Local.Grid
public import J2.HundredEight.FourTerminal
public import J2.Poles.OuterClock
public import J2.Transfer.Translated

/-! # First contact with a shifted reverse edge of width less than five -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R S U V : Plane K} {A B f g : K[X]} {a b i j n : ℕ} {z w J : K}

omit [CharZero K] [IsAlgClosed K] in
theorem contact (h : Starts P 48) (hbad : ¬ Bound (inward 9 1) P (-432)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a < 9*b ∧
      Bound (inward a b) P (-((a:ℤ)*(48:ℕ))) ∧
      ∃ t ∈ (front P 48 a b).support, t 1 < 48 := by
  obtain ⟨t,ht,ht'⟩ := not_forall.mp hbad |>.imp (fun _ => not_forall.mp)
  rw [wt_inward] at ht'
  have hn : ¬ Bound (-axis 1) P (-(↑(48 : ℕ) : ℤ)) := by
    intro hb
    have hh := hb t ht
    rw [wt_neg,wt_axis] at hh
    omega
  obtain ⟨u,v,hu,hv,hb,m,hm,hlt⟩ := h.horizontal.bound.next h.low.bound hn
  obtain ⟨a,b,d,ha,hb',hd,hcop,rfl,rfl⟩ := reduce_pair hv hu
  rw [blend_inward] at hb hm
  have hw : ∀ m, wt (inward (d*a) (d*b)) m = d*wt (inward a b) m := by
    intro n; rw [wt_inward,wt_inward]; ring
  have he : d*b*0 + d*a*(-(↑(48:ℕ):ℤ)) = d*(-((a:ℤ)*(48:ℕ))) := by ring
  rw [rescale_face hd.ne' hw he] at hm
  have hp : Bound (inward a b) P (-((a:ℤ)*(48:ℕ))) := by
    intro n hn
    have hh := hb n hn
    rw [hw,he] at hh
    exact le_of_mul_le_mul_left hh hd
  rw [wt_neg,wt_axis] at hlt
  refine ⟨a,b,ha,hb',hcop,?_,hp,m,hm,by omega⟩
  have hh := hp _ ht
  rw [wt_inward] at hh
  by_contra! hge
  have ha' : 9*(b:ℤ) ≤ a := by omega
  have ht' : -432 < -(1:ℤ)*t 0-9*t 1 := by omega
  have ht1 : (t 1:ℤ) < 48 := by omega
  norm_num at hh
  linarith only [hh,mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr ht1.le),
    mul_lt_mul_of_pos_left ht' (Nat.cast_pos.mpr hb' : (0:ℤ) < b)]

omit [CharZero K] [IsAlgClosed K] in
theorem sparse (hp : Grid P 0 3 0) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hu : a < 9*b) (hd : 2*(9*(b:ℤ)-a) ∣ 3*(b:ℤ)+a) :
    Gaps 3 (col (front P 48 a b)) := by
  intro i j hi hj hij
  obtain ⟨q,hq,he,hg⟩ := hp.gap hc hb hi hj hij
  rw [mul_zero,add_zero] at hg
  by_contra! hbad
  have : b*q ≤ 2 := by omega
  have b2 : b ≤ 2 := (Nat.le_mul_of_pos_right _ hq).trans this
  have q2 : q ≤ 2 := (Nat.le_mul_of_pos_left _ hb).trans this
  have a17 : a ≤ 17 := by omega
  clear hi hj hp hc
  interval_cases b <;> interval_cases q <;> norm_num at hg this <;>
    interval_cases a <;> omega

theorem reverse_bound
    (h : Starts P 48) (hg : Grid P 0 3 0)
    (h₁ : ∀ t ∈ P.support, t 1 = 47 → 9 ≤ t 0)
    (hj : localJac 432 576 P Q = MvPolynomial.C J*x K^1011) (hn : J ≠ 0)
    (ho : ∀ a b : ℕ, 0 < a → 0 < b → a < 9*b →
      Bound (inward a b) P (-((a:ℤ)*(48:ℕ))) →
      ∀ z : K, 24 ∣ (col (front P 48 a b)).rootMultiplicity z) :
    Bound (inward 9 1) P (-432) := by
  by_contra hh
  obtain ⟨a,b,ha,hb,hc,hu,hp,t,ht,ht'⟩ := contact h hh
  let f := col (front P 48 a b)
  have hw : inward a b 0 ≠ 0 := neg_ne_zero.mpr (Nat.cast_pos.mpr hb).ne'
  have hf : f ≠ 0 := (h.top hp).faceCol_ne hw
  have hdeg : f.natDegree = 48 := by
    have hd := h.column_degree ha hb hp
    rw [hp.border_reindex] at hd
    exact hd
  have ht0 : f.rootMultiplicity 0 < 48 := by
    have hc' : f.coeff (t 1) ≠ 0 := profile_mem (homogeneous_face _ _ _)
      (by decide : (1:Fin 2) ≠ 0) hw ht
    have hle := order_le_degree f 0
    by_contra! h'
    obtain ⟨c,_,he⟩ := full_multiplicity hf hdeg (z := 0) (by omega)
    simp [he,coeff_X_pow,ht'.ne] at hc'
  have hlt (z : K) : f.rootMultiplicity z < 48 := by
    by_cases hz : z = 0
    · rwa [hz]
    have hle := order_le_degree f z
    by_contra! h'
    obtain ⟨c,hc',he⟩ := full_multiplicity hf hdeg (z := z) (by omega)
    have hc0 : f.coeff 47 ≠ 0 := he.symm ▸ coeff_second_power hz (by decide : 0 < 48) hc'
    obtain ⟨m,hm,hm'⟩ := profile_hit (i := 1) hc0
    obtain ⟨hm,he'⟩ := mem_face_iff.mp hm
    have h₀ := h₁ _ hm hm'
    rw [wt_inward,hm'] at he'
    norm_num at he'
    have := Nat.mul_le_mul_left b h₀
    have : 9*(b:ℤ) ≤ (b:ℤ)*m 0 := by exact_mod_cast (by nlinarith : 9*b ≤ b*m 0)
    omega
  have hq : Bound (inward a b) Q 0 := by
    intro m _
    rw [wt_inward]
    exact neg_nonpos.mpr (by positivity)
  have he : 0 < 432*(b:ℤ)-a*48 := by omega
  let E := (432*(b:ℤ)-a*48).toNat
  let F := b*576
  have hE : (E:ℤ) = 432*(b:ℤ)-a*48 := Int.toNat_of_nonneg he.le
  have hh' := inward_source hp hq hj
  rw [show (b:ℤ)*432 + -(↑a * ↑(48:ℕ)) = E by rw [hE]; norm_num; ring,
    show (b:ℤ)*576+0 = F by simp [F]] at hh'
  have hB : border (reindex (inward a b) (-((a:ℤ)*(48:ℕ))) 1 P) = f :=
    hp.border_reindex 1
  have ht2 : (-(↑a * ↑(48:ℕ)) + 0 + ↑a + (b:ℤ)*↑(1011:ℕ)).toNat = E+F+(3*b+a) := by
    unfold F; omega
  rw [ht2] at hh'
  obtain ⟨_,z,hz,hd⟩ := outer_alternative (by rw [hB,hdeg]; decide) hh'
    (mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) hn) (by omega)
    (by rw [hB,hdeg]; push_cast; omega) (by rw [hB,hdeg]; intro z; exact (hlt z).ne)
  rw [hB] at hz hd
  have hz' : f.rootMultiplicity z = 24 := by
    have hz₁ : 24 ∣ f.rootMultiplicity z := ho _ _ ha hb hu hp z
    have := hlt z
    omega
  rw [hz'] at hd
  push_cast at hd
  have hdv : 2*(9*(b:ℤ)-a) ∣ 3*(b:ℤ)+a := by
    apply (mul_dvd_mul_iff_right (by decide : (24:ℤ) ≠ 0)).mp
    convert hd using 1
    · rw [hE]; ring
    · ring
  obtain ⟨z,_,hz,hu'⟩ := (sparse hg ha hb hc hu hdv).order_at_zero hf (ht0.trans_eq hdeg.symm)
  have hz₁ : 24 ∣ f.rootMultiplicity z := ho _ _ ha hb hu hp z
  change 0 < f.rootMultiplicity z at hz
  change f.rootMultiplicity 0 + 3*f.rootMultiplicity z ≤ f.natDegree at hu'
  omega

end J2.ThreeEightyFour.Triad
