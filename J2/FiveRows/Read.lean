module

public import J2.FiveRows.Board

/-! # The finite equations from the simultaneous change of the three polynomials -/

@[expose] public section
noncomputable section
namespace J2.FiveRows
open Polynomial Residue Poles Cluster Fold FoldPlane Sixteen

variable {K : Type*} [Field K] {T U : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {P Q A W : Plane K} {J : K}

def collect (P Q W A : Plane K) (J : K) (S : Board K) (r : ℕ) : Series K :=
  if r = 0 then fun k m => if k = 0 ∧ m = 6 then J else 0
  else if r ≤ 4 then S r
  else if r = 5 then tab A
  else if r = 6 then tab P
  else if r = 7 then tab Q
  else if r = 8 then tab W
  else 0

theorem collect_small (hr : 0 < r) (hl : r ≤ 4) :
    collect P Q W A J T r = T r := by
  rw [collect,ite_eq_right (by omega),ite_eq_left hl]

theorem Simple.support (h : Simple P Q W A f b J)
    (g : ∀ n, 0 < n → n ≤ 4 → FoldPlane.Moment (tab P) (T n) b n)
    (r k m : ℕ) (hm : m ≤ limit r) (hn : collect P Q W A J T r k m ≠ 0) :
    cell r k m = true := by
  apply cell_spec.mpr
  unfold collect at hn
  split at hn
  · change (if k = 0 ∧ m = 6 then J else 0) ≠ 0 at hn
    split at hn
    · exact Or.inl ⟨by assumption,by assumption⟩
    contradiction
  split at hn
  · have ht := (g r (by omega) (by assumption)).sparse k m hn
    exact Or.inr (.inl ⟨by omega,by omega,ht⟩)
  split at hn
  · subst r
    change m ≤ 2 at hm
    have ht : k ≤ 3 := le_of_not_gt fun hh => hn (h.middle k m hh)
    refine .inr (.inr (.inl ⟨rfl,ht,?_⟩))
    rintro rfl
    by_contra! he
    exact hn (h.low m (by omega) (by omega))
  split at hn
  · subst r
    have ht : m ≤ 6 := le_of_not_gt fun hh => hn (by
      rw [tab,← coeffX_coeff,h.top.coeffX_zero (by omega),coeff_zero])
    have hv := h.p k m ht hn
    refine .inr (.inr (.inr (.inl ⟨rfl,ht,hv.1,hv.2,?_⟩)))
    rintro ⟨rfl,rfl⟩; exact hn h.fourth
  split at hn
  · subst r
    refine .inr (.inr (.inr (.inr (.inl ⟨rfl,le_of_not_gt fun hh => hn (h.large _ _ hh),
      fun ht => h.q k m ht hn,?_⟩))))
    rintro ⟨rfl,rfl⟩; exact hn h.eighth
  split at hn
  · subst r
    refine .inr (.inr (.inr (.inr (.inr ⟨rfl,h.w k m hm hn,?_,?_⟩))))
    · rintro ⟨rfl,rfl⟩; exact hn h.zero
    rintro ⟨rfl,rfl⟩; exact hn h.sixth
  exact (hn rfl).elim

theorem Simple.sheet (h : Simple P Q W A f b J) : ∃ T, Sheet T f b := by
  choose! S hs using h.moments
  let T := collect P Q W A J S
  have hp : T 6 = tab P := rfl
  have hq : T 7 = tab Q := rfl
  have hw : T 8 = tab W := rfl
  have ha : T 5 = tab A := rfl
  have hh (r : ℕ) (hr : 0 < r) (hl : r ≤ 4) : T r = S r := collect_small hr hl
  refine ⟨T,⟨h.support hs,?_,?_,?_,?_,?_⟩,h.bn,h.jn,h.base,?_,?_,?_,?_,
    P,W,h.contact,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  · intro k m hm
    rw [hp,hq,← tab_cross,tab,h.first.entry_eq (by omega),entry_monomial]
    exact if_congr ⟨fun ⟨a,b⟩ => ⟨b.symm,a.symm⟩,fun ⟨a,b⟩ => ⟨b.symm,a.symm⟩⟩ rfl rfl
  · intro k m hm
    rw [hp,hw,← tab_cross,tab,h.left.entry_eq (by omega),← tab,
      ← map_ofNat (MvPolynomial.C : K →+* Plane K),tab_pad,hq]
  · intro k m hm
    rw [hq,hw,← tab_cross,tab,h.right.entry_eq (by omega),← tab,
      ← map_ofNat (MvPolynomial.C : K →+* Plane K),tab_pad,sq,hp]
    simp only [tab_mul,FiveTable.square]
  · intro k m hm
    rw [hp,tab,h.square.entry_eq (by omega),← tab,sq,tab_mul,ha]
    rfl
  · intro r hr hr' k m hk hm ht
    rw [hh r hr hr',hp]; exact (hs r hr hr').log _ _ hk hm ht
  · intro k; rw [ha,← tab_border,h.root]
  · intro k
    rw [hp,← tab_border,← coeffX_zero,coeffX_eq h.square (by decide),coeffX_zero,map_pow,h.root]
  · intro k
    rw [hq,← tab_border,← coeffX_zero,coeffX_eq h.cube (by decide),coeffX_zero,map_pow,h.root]
  intro r hr hr'
  rw [hh r hr hr',(hs r hr hr').base]

end J2.FiveRows
