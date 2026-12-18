module

public import J2.Eight351.Lead

/-! # All rows of the nonzero minor stay on the central site -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial Poles Residue
open scoped Classical

open Octuple Minors Hankel

variable {K : Type*} [Field K] {P Q G D U : Plane K} {f g : K[X]}
    {j k l m n : ℕ} {J z w : K} {μ : ℕ → K} {u a b c v : K} {T : ℕ → Plane K} {p q r i : ℕ}

variable [CharZero K] [IsAlgClosed K]

private theorem keep {M : ℕ → K[X]} {c : ℤ}
    (t : Minors.Table P Q P (k+l) 10000 1 M) (hk : 0 < k) (hl : 0 < l)
    (hs : Moment.Ratio P Q k r c) (hc : c*↑(k+l:ℕ) ≤ k)
    (hq : q = 1 ∨ q = 2)
    (hi : i+(q+2*1+2)*k < 10000) (ha : (principal M q).det.coeff i ≠ 0)
    (ht : q*k+i ≤ q*r+q*q) (hz : (border P).rootMultiplicity 0 = k)
    (hn : 6 ≤ n) (hw : ∀ z, z ≠ 0 → n*(border P).rootMultiplicity z ≤ k) :
    Shares P k q := by
  obtain ⟨h,j,R,S,D,A,hq',td,hd,hN,hr,hs',ha',he⟩ :=
    t.concentrate hk hl hs hc hi (I := (Fin.val : Fin q → ℕ)) (J := Fin.val)
      (fun r => by omega) (fun s => by omega) ha ht hz (by omega : 2*q ≤ n+1) hw
  have eq : h = q := by omega
  subst h
  intro a b h₁ h₂ hb x
  exact td.allocation_at hk hd hs (less_count hc (by omega)) hN hr hs' ha' he h₁
    (by omega) (Nat.mul_lt_mul_of_pos_right h₂ hk) hb x

theorem propagate (h : Poles.Data 2 3 3 2 30 4 P Q D f J) (s : Trio f z w u)
    (hp : 0 < p) (hp' : p ≤ 4) (he : k+6*p = 60) (hf : Level (dir p 1) P 60)
    (hz : (faceCol (dir p 1) 60 P).rootMultiplicity 0 = k) :
    ∃ q, (q = 1 ∨ q = 2) ∧ Shares (reindex (dir p 1) 60 1 P) k q := by
  have ht : Residue.Table P Q D 60 90 4 := h.table
  choose T hT using MomentOrder.moment_table ht (by decide) (by decide)
  obtain ⟨q,hq,hd⟩ := lead h.toFace s hT
  let a := p*4-1
  have ha : a+1 = p*4 := by unfold a; omega
  obtain ⟨i,M,t,hi,hM⟩ := outside ht hT (k := 124) (by decide) (a := 1) hf ha hp
    (d := 1) (I := (Fin.val : Fin q → ℕ)) (J := Fin.val)
    (fun r => by omega) (fun s => by omega) (i := q*3) (j := if q = 1 then 121 else 250)
    (by rcases hq with rfl|rfl <;> simp [Fin.sum_univ_succ]) hd 10000
  have hsrc : Source (invert 4 60 P) (invert 4 90 Q) 234 351 2 :=
    ht.source h.source (by decide) (by decide) (by decide)
  obtain ⟨hh,hw⟩ := Residue.tilt ht.first hf ha
  have hx := hsrc.change (by decide) (by omega : a*60 ≤ p*234) hh
  rw [hw,show p*234-a*60 = k by omega] at hx
  norm_num at t hx
  have hU : Bound (dir p 1) P 60 := hf
  have hn : (faceCol (dir p 1) 60 P).natDegree = 60 := by
    have hv : idx 0 60 ∈ P.support := by
      rw [MvPolynomial.mem_support_iff,← entry,← slice_coeff,ht.monic.top,coeff_one_zero]
      exact one_ne_zero
    simpa using hf.faceCol_degree hv (by simp; omega) (by simp)
  have hsep : Gaps p (faceCol (dir p 1) 60 P) := by
    simpa only [Nat.sub_add_cancel hp] using
      Poles.separated (P := P) (w := dir p 1) (A := 60) (p := p-1)
        (by simp) (by simp; omega)
  have hnz : faceCol (dir p 1) 60 P ≠ 0 :=
    fun h₀ => by rw [h₀,natDegree_zero] at hn; omega
  have hl (x : K) (hnx : x ≠ 0) : (10-p)*
      (border (reindex (dir p 1) 60 1 P)).rootMultiplicity x ≤ k := by
    rw [hU.border_reindex]
    have hb := hsep.mass hnz hnx
    rw [hz,hn] at hb
    have hu := Nat.le_of_mul_le_mul_left (show p*(faceCol (dir p 1) 60 P).rootMultiplicity x ≤ p*6
      by rw [mul_comm p 6]; omega) hp
    exact (Nat.mul_le_mul_left _ hu).trans (by omega)
  have ht' : 60 = k+6*p := he.symm
  rw [ht'] at t
  refine ⟨q,hq,keep (i := i) t (by omega) (by omega) (MomentOrder.ratio_of_source hx)
    (by rw [← ht']; omega) hq ?_ hM ?_ (by rwa [hU.border_reindex]) (by omega) hl⟩
  all_goals rcases hq with rfl|rfl <;> norm_num [Fin.sum_univ_succ] at hi ⊢ <;> omega

end J2.Eight351
