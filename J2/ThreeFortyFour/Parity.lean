module

public import J2.ThreeFortyFour.Singular
public import J2.Minors.Leading
public import J2.Minors.Reflect

/-! # Even and odd blocks in the three principal minors at a half-integral slope -/

@[expose] public section
noncomputable section
namespace J2.ThreeFortyFour.Nine
open Polynomial Matrix Minors

variable {K : Type*} [Field K] {k : ℕ → K} {a b n i : ℕ}

def moment (k : ℕ → K) (j : ℕ) := if 2 ∣ j then k (5+j/2) else 0
def matrix (k : ℕ → K) (n : ℕ) := Matrix.of fun r s : Fin n => moment k (r.val+s.val)
def band (k : ℕ → K) (j n : ℕ) := Matrix.of fun r s : Fin n => k (j+r.val+s.val)

theorem parity (k : ℕ → K) (he : a+b = n) (hl : b ≤ a) (hr : a ≤ b+1) :
    (matrix k n).det = (band k 5 a).det * (band k 6 b).det := by
  let f : Fin a ⊕ Fin b → Fin n := Sum.elim
    (fun i => ⟨2*i.val,by omega⟩) (fun i => ⟨2*i.val+1,by omega⟩)
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simp [he]⟩
    rintro (i|i) (j|j) h <;> simp only [f,Sum.elim_inl,Sum.elim_inr,Fin.mk.injEq] at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  let e := Equiv.ofBijective f hf
  have hb : (matrix k n).submatrix e e =
      fromBlocks (band k 5 a) 0 0 (band k 6 b) := by
    ext (r|r) (s|s) : 2
    · change moment k (2*r.val+2*s.val) = k _
      rw [moment,ite_eq_left (by omega)]
      congr 1; omega
    · change moment k (2*r.val+(2*s.val+1)) = 0
      rw [moment,ite_eq_right (by omega)]
    · change moment k (2*r.val+1+2*s.val) = 0
      rw [moment,ite_eq_right (by omega)]
    · change moment k (2*r.val+1+(2*s.val+1)) = k _
      rw [moment,ite_eq_left (by omega)]
      congr 1; omega
  rw [← det_submatrix_equiv_self e,hb,det_fromBlocks_zero₂₁]

theorem pair_det (k : ℕ → K) (j : ℕ) :
    (band k j 2).det = pair (k j) (k (j+1)) (k (j+2)) := by
  rw [det_fin_two]
  rfl

theorem triple_det (k : ℕ → K) (j : ℕ) :
    (band k j 3).det = triple (k j) (k (j+1)) (k (j+2)) (k (j+3)) (k (j+4)) := by
  rw [det_fin_three]
  simp only [band,of_apply,Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 from rfl,
    Nat.add_zero,Nat.add_assoc,triple,pair,tail]
  norm_num
  ring

theorem of_dets (h₄ : (matrix k 4).det = 0) (h₅ : (matrix k 5).det = 0)
    (h₆ : (matrix k 6).det = 0) : Singular k := by
  rw [parity k (a := 2) (b := 2) rfl le_rfl (by decide),pair_det,pair_det] at h₄
  rw [parity k (a := 3) (b := 2) rfl (by decide) le_rfl,triple_det,pair_det,mul_comm] at h₅
  rw [parity k (a := 3) (b := 3) rfl le_rfl (by decide),triple_det,triple_det] at h₆
  refine ⟨h₄,h₅,?_⟩
  change triple (k 5) (k 6) (k 7) (k 8) (k 9) *
    (pair (k 6) (k 7) (k 8)*k 10 + tail (k 6) (k 7) (k 8) (k 9)) = 0 at h₆
  rw [mul_add,← mul_assoc,mul_comm _ (pair ..),h₅,zero_mul,zero_add] at h₆
  exact h₆

theorem vanish_of {M : ℕ → K[X]} {u : K} (hu : u ≠ 0)
    (h : ∀ j ≤ 10, At (10+j) (expand K 2 (M j)) (u * moment k j))
    (hn : n ≤ 6)
    (hi : (∑ r : Fin n, (10+r.val)) + (∑ s : Fin n, s.val) = i*2)
    (hz : X^i ∣ (block M (Fin.val : Fin n → ℕ) Fin.val).det →
      (block M (Fin.val : Fin n → ℕ) Fin.val).det.coeff i = 0) :
    (matrix k n).det = 0 := by
  let π := (expand K 2).toRingHom
  let A := block M (Fin.val : Fin n → ℕ) Fin.val
  have he (r s : Fin n) : At (10+r.val+s.val) (π.mapMatrix A r s)
      ((u • matrix k n) r s) := by
    rw [Nat.add_assoc]
    exact h _ (by omega)
  have ht := At.det (r := fun r => 10+r.val) (s := Fin.val) he
  rw [hi,← RingHom.map_det,det_smul,Fintype.card_fin] at ht
  have hd : X^i ∣ A.det := by
    obtain ⟨W,hW,_⟩ := ht
    change expand K 2 A.det = X^(i*2)*W at hW
    refine X_pow_dvd_iff.mpr fun j hj => ?_
    rw [← coeff_expand_mul (by decide : 0 < 2) A.det,hW,coeff_X_pow_mul']
    simp only [ite_eq_right (show ¬ i*2 ≤ j*2 by omega)]
  have hw := ht.coeff
  change (expand K 2 A.det).coeff (i*2) = _ at hw
  rw [coeff_expand_mul (by decide : 0 < 2),show A.det.coeff i = 0 from hz hd] at hw
  exact (mul_eq_zero.mp hw.symm).resolve_left (pow_ne_zero _ hu)

theorem vanish {M : ℕ → K[X]} {u : K} (hu : u ≠ 0)
    (h : ∀ j ≤ 10, At (10+j) (expand K 2 (M j)) (u * moment k j))
    (hn : n ≤ 6)
    (hi : (∑ r : Fin n, (10+r.val)) + (∑ s : Fin n, s.val) = i*2)
    (hz : (block M (Fin.val : Fin n → ℕ) Fin.val).det.coeff i = 0) :
    (matrix k n).det = 0 := by
  exact vanish_of hu h hn hi (fun _ => hz)

end J2.ThreeFortyFour.Nine
