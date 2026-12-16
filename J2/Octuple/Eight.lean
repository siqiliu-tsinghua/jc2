module

public import J2.Octuple.Pair

/-! # The eight-row determinant at two terminal eightfold roots -/

@[expose] public section
noncomputable section
namespace J2.Octuple
open Polynomial Residue Poles Eightfold Minors Hankel

variable {K : Type*} [Field K] {P Q G D U : Plane K} {f g : K[X]}
    {j k l m n : ℕ} {J z w : K} {μ : ℕ → K} {ν : ℕ → K}
variable [CharZero K] [IsAlgClosed K]

theorem Pair.entry (h : Pair P Q m z w) (h₁ : Local P Q z w μ) (h₂ : Local P Q w z ν)
    (hu : border D = border P) (t : Read P (vertical (weight z w j k)*Q) D m 30 g)
    (hi : l ≤ 6) (hj : j ≤ 8) (hk : k ≤ 8) (hl : l ≤ j) (hl' : l < k)
    (he : l = j → k = 8) :
    At (9+l) (expand K 3 g) (if l = j then μ l else 0) := by
  obtain ⟨A,B,a,b,ha,hb,ea,eb,hd⟩ := h.decompose t hu
  rw [show weight z w j k = weight w z k j by rw [weight,weight,mul_comm]] at hb
  obtain ⟨hh,hu⟩ := h₁.read hj ha ea
  have hright : At (9+l) (expand K 3 b) 0 := At.zero (h₂.read hk hb eb).1 (by omega)
  have hleft : At (9+l) (expand K 3 a) (if l = j then μ l else 0) := by
    split
    next e => subst j; exact hu hi (he rfl)
    next e => exact At.zero hh (by omega)
  apply At.expand_congr _ hd (by omega)
  rw [map_add]
  simpa only [add_zero] using hleft.add hright

theorem Pair.same (h : Pair P Q m z w) (h₁ : Local P Q z w μ) (h₂ : Local P Q w z ν)
    (hu : border D = border P) (r s : Fin 4) (t : Read P (vertical (weight z w r.val 4)*vertical (weight z w s.val 4)*Q)
      D m 30 g) :
    At (9+r.val+s.val) (expand K 3 g) (four μ r s) := by
  rw [← map_mul,show weight z w r.val 4 * weight z w s.val 4 =
      weight z w (r.val+s.val) 8 by unfold weight; rw [pow_add]; ring] at t
  simpa only [add_assoc,ite_true,four,Matrix.of_apply] using
    h.entry h₁ h₂ hu t (l := r.val+s.val) (by omega) (by omega) le_rfl le_rfl (by omega)
      (fun _ => rfl)

theorem Pair.cross (h : Pair P Q m z w) (h₁ : Local P Q z w μ) (h₂ : Local P Q w z ν)
    (hu : border D = border P) (r s : Fin 4) (t : Read P (vertical (weight z w r.val 4)*vertical (weight w z s.val 4)*Q)
      D m 30 g) : At (9+r.val+s.val) (expand K 3 g) 0 := by
  rw [← map_mul,show weight z w r.val 4 * weight w z s.val 4 =
      weight z w (r.val+4) (s.val+4) by unfold weight; rw [pow_add,pow_add]; ring] at t
  have hn : r.val+s.val ≠ r.val+4 := by omega
  simpa only [add_assoc,ite_eq_right hn] using
    h.entry h₁ h₂ hu t (l := r.val+s.val) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)

abbrev Slot := Fin 4 ⊕ Fin 4

def basis (z w : K) : Slot → K[X] :=
  Sum.elim (fun r => weight z w r.val 4) (fun r => weight w z r.val 4)

def level : Slot → ℕ := Sum.elim Fin.val Fin.val

omit [CharZero K] [IsAlgClosed K] in
theorem degree (z w : K) (r : Slot) : (basis z w r).natDegree ≤ 7 := by
  have h (z w : K) (i : Fin 4) : (weight z w i.val 4).natDegree ≤ 7 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C]
    omega
  cases r <;> exact h _ _ _

theorem Pair.full {M : ℕ → K[X]} (h : Pair P Q m z w) (h₁ : Local P Q z w μ)
    (h₂ : Local P Q w z ν) (t : Minors.Table P Q D m 30 7 M)
    (hd : border D = border P) :
    X^32 ∣ (principal M 8).det ∧ (principal M 8).det.coeff 32 ≠ 0 := by
  obtain ⟨A,ha,c,hc⟩ := t.change_scale (finSumFinEquiv : Slot ≃ Fin 8) (basis z w) (degree z w)
  let π := (expand K 3).toRingHom
  let G := Matrix.fromBlocks (four μ) 0 0 (four ν)
  have hg : G.det ≠ 0 := by
    rw [show G = _ from rfl,Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero h₁.det h₂.det
  have hw (r s : Slot) :
      At ((9+level r)+level s) (π.mapMatrix A r s) (G r s) := by
    rcases r with r|r <;> rcases s with s|s
    · exact h.same h₁ h₂ hd r s (ha (.inl r) (.inl s))
    · exact h.cross h₁ h₂ hd r s (ha (.inl r) (.inr s))
    · exact h.symm.cross h₂ h₁ hd r s (ha (.inr r) (.inl s))
    · exact h.symm.same h₂ h₁ hd r s (ha (.inr r) (.inr s))
  have H := (At.det (r := fun r => 9+level r) (s := level) hw)
  have hs : (∑ r : Slot, (9+level r))+(∑ s : Slot, level s) = 32*3 := by
    simp [Fintype.sum_sum_type,Fin.sum_univ_succ,level]
  rw [hs,← RingHom.map_det] at H
  change At (32*3) (expand K 3 A.det) G.det at H
  have hn := H.coeff.trans_ne hg
  rw [coeff_expand_mul (by decide : 0 < 3),hc] at hn
  refine ⟨X_pow_dvd_iff.mpr ?_,right_ne_zero_of_mul hn⟩
  intro i hi
  have he := (H.smaller (show i*3 < 32*3 by omega)).coeff
  rw [coeff_expand_mul (by decide : 0 < 3),hc] at he
  exact (mul_eq_zero.mp he).resolve_left (left_ne_zero_of_mul hn)

theorem exclude (h : Poles.Data 2 3 3 2 27 4 P Q D f J) (hne : z ≠ w)
    (hz : f.rootMultiplicity z = 8) (hw : f.rootMultiplicity w = 8)
    (hr : ∀ t, t ≠ z → t ≠ w → f.rootMultiplicity t ≤ 1) : False := by
  have u := h.toFace
  have hp : Pair P Q 54 z w := by
    refine ⟨by decide,hne,?_,?_,?_,u.source⟩
    · rw [h.first,order_pow h.monic.ne_zero,hz]
    · rw [h.first,order_pow h.monic.ne_zero,hw]
    intro t h₁ h₂
    rw [h.first,order_pow h.monic.ne_zero]
    have := hr t h₁ h₂
    omega
  obtain ⟨μ,h₁⟩ := local_block u hz hne
  obtain ⟨ν,h₂⟩ := local_block u hw hne.symm
  have ht : Residue.Table P Q D 54 81 4 := h.table
  choose T hT using MomentOrder.moment_table ht (by decide) (by decide)
  have hd := (hp.full h₁ h₂ (forward_table hT) rfl).2
  have hs : Source (invert 4 54 P) (invert 4 81 Q) 210 315 2 :=
    ht.source hp.source (by decide) (by decide) (by decide)
  exact hd (ceiling ht hT (by decide) (k := 112) (by decide)
    (MomentOrder.ratio_of_source hs) (by decide)
    (I := (Fin.val : Fin 8 → ℕ)) (J := Fin.val) (d := 7)
    (fun r => by omega) (fun s => by omega)
    (i := 32) (j := 1088) (by simp [Fin.sum_univ_succ]) (by decide))

end J2.Octuple
