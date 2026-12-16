module

public import J2.Octuple.Signal
public import J2.Minors.Cost
public import J2.Minors.Tilt
public import J2.Poles.Spacing

/-! # Occupancy of the main reverse center at equality -/

@[expose] public section
noncomputable section
namespace J2.Octuple
open Polynomial Residue Poles Eightfold Minors Hankel

variable {K : Type*} [Field K] {P Q G D U : Plane K} {f g : K[X]}
    {j k l m n : ℕ} {J z w : K} {μ : ℕ → K} {u a b c v : K} {T : ℕ → Plane K} {p h r i x₀ : ℕ}

def Shares (P : Plane K) (k h : ℕ) : Prop :=
  ∀ ⦃a b : ℕ⦄, 0 < a → a < b → Bound (inward a b) P (-((a:ℤ)*k)) →
    ∀ x, k ∣ h*(faceCol (inward a b) (-((a:ℤ)*k)) P).rootMultiplicity x

variable [CharZero K] [IsAlgClosed K]

private theorem keep {M : ℕ → K[X]} {c : ℤ}
    (t : Minors.Table P Q P (k+l) 10000 2 M) (hk : 0 < k) (hl : 0 < l)
    (hs : Moment.Ratio P Q k r c) (hc : c*↑(k+l:ℕ) ≤ k)
    (hi : i+9*k < 10000) (ha : (principal M 3).det.coeff i ≠ 0)
    (ht : 3*k+i ≤ 3*r+9) (hz : (border P).rootMultiplicity 0 = k)
    (hn : 5 ≤ n) (hw : ∀ z, z ≠ 0 → n*(border P).rootMultiplicity z ≤ k) :
    ∃ h, (h = 3 ∨ h = 2 ∧ n = 5) ∧ Shares P k h := by
  obtain ⟨h,j,R,S,D,A,hq,td,hd,hN,hr,hs',ha',he⟩ :=
    t.concentrate hk hl hs hc hi (I := (Fin.val : Fin 3 → ℕ)) (J := Fin.val)
      (fun r => by omega) (fun s => by omega) ha ht hz (by omega : 2*3 ≤ n+1) hw
  refine ⟨h,by omega,?_⟩
  intro a b h₁ h₂ hb x
  exact td.allocation_at hk hd hs (less_count hc (by omega)) hN hr hs' ha' he h₁
    (by omega) (Nat.mul_lt_mul_of_pos_right h₂ hk) hb x

set_option maxHeartbeats 500000 in
/-- The row budget is 9. A pole of size six costs at least five, so all
three rows stay at zero except for a possible tie at p = 4. -/
theorem propagate (h : Poles.Data 2 3 3 2 27 4 P Q D f J) (s : Trio f z w u)
    (hp : 0 < p) (hp' : p ≤ 4) (he : k+6*p = 54) (hf : Level (dir p 1) P 54)
    (hz : (faceCol (dir p 1) 54 P).rootMultiplicity 0 = k) :
    ∃ q, (q = 3 ∨ q = 2 ∧ p = 4) ∧ Shares (reindex (dir p 1) 54 1 P) k q := by
  have ht : Residue.Table P Q D 54 81 4 := h.table
  choose T hT using MomentOrder.moment_table ht (by decide) (by decide)
  have hd := three_lead h.toFace s hT
  let a := p*4-1
  have ha : a+1 = p*4 := by unfold a; omega
  obtain ⟨i,M,t,hi,hM⟩ := outside ht hT (k := 112) (by decide) (a := 1) hf ha hp
    (d := 2) (I := (Fin.val : Fin 3 → ℕ)) (J := Fin.val)
    (fun r => by omega) (fun s => by omega) (i := 9) (j := 351)
    (by simp [Fin.sum_univ_succ]) hd 10000
  have hsrc : Source (invert 4 54 P) (invert 4 81 Q) 210 315 2 :=
    ht.source h.source (by decide) (by decide) (by decide)
  obtain ⟨hh,hw⟩ := Residue.tilt ht.first hf ha
  have hx := hsrc.change (by decide) (by omega : a*54 ≤ p*210) hh
  rw [hw,show p*210-a*54 = k by omega] at hx
  norm_num [Fin.sum_univ_succ] at hi t hx
  have hU : Bound (dir p 1) P 54 := hf
  have hn : (faceCol (dir p 1) 54 P).natDegree = 54 := by
    have hv : idx 0 54 ∈ P.support := by
      rw [MvPolynomial.mem_support_iff,← entry,← slice_coeff,ht.monic.top,coeff_one_zero]
      exact one_ne_zero
    simpa using hf.faceCol_degree hv (by simp; omega) (by simp)
  have hsep : Gaps p (faceCol (dir p 1) 54 P) := by
    simpa only [Nat.sub_add_cancel hp] using
      Poles.separated (P := P) (w := dir p 1) (A := 54) (p := p-1)
        (by simp) (by simp; omega)
  have hnz : faceCol (dir p 1) 54 P ≠ 0 :=
    fun h₀ => by rw [h₀,natDegree_zero] at hn; omega
  have hl (x : K) (hnx : x ≠ 0) : (9-p)*
      (border (reindex (dir p 1) 54 1 P)).rootMultiplicity x ≤ k := by
    rw [hU.border_reindex]
    have hb := hsep.mass hnz hnx
    rw [hz,hn] at hb
    have hu := Nat.le_of_mul_le_mul_left (show p*(faceCol (dir p 1) 54 P).rootMultiplicity x ≤ p*6
      by rw [mul_comm p 6]; omega) hp
    exact (Nat.mul_le_mul_left _ hu).trans (by omega)
  have ht' : 54 = k+6*p := he.symm
  rw [ht'] at t
  obtain ⟨q,hq,hq'⟩ := keep (i := i) t (by omega) (by omega) (MomentOrder.ratio_of_source hx)
    (by rw [← ht']; omega) (by omega) hM (by omega) (by rwa [hU.border_reindex]) (by omega) hl
  exact ⟨q,by omega,hq'⟩

end J2.Octuple
