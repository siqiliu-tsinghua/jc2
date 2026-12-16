module

public import J2.MixedRows.Extract

/-! # Reading the mixed moment system from the folded polynomials -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Polynomial Residue Fold FoldPlane Sixteen

variable {K : Type*} [Field K] {T U V : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {P Q W : Plane K} {J : K}

open FiveRows (Raw RootMoment)
open FiveTable
variable {D : Plane K}

def collect (P Q D : Plane K) (J : K) (S : Board K) (r : ℕ) : Series K :=
  if r = 0 then fun k m => if k = 0 ∧ m = 6 then J else 0
  else if r ≤ 7 then trim (S r) r
  else if r = 8 then tab P
  else if r = 9 then tab Q
  else if r = 10 then tab D
  else 0

theorem support (h : Raw P Q W f b J)
    (g : ∀ n, 0 < n → n ≤ 7 → RootMoment (tab P) (T n) b n)
    (hd : ∀ k m, m ≤ 11 → tab D k m ≠ 0 → cell 10 k m = true)
    (r k m : ℕ) (hm : Low r m) (hn : collect P Q D J T r k m ≠ 0) :
    cell r k m = true := by
  unfold collect at hn
  split at hn
  · change (if k = 0 ∧ m = 6 then J else 0) ≠ 0 at hn
    split at hn
    · apply cell_spec.mpr
      exact Or.inl ⟨by assumption,by assumption⟩
    contradiction
  split at hn
  · unfold trim at hn
    split at hn
    · have ht := (g r (by omega) (by assumption)).sparse k m hn
      apply cell_spec.mpr
      exact .inr (.inl ⟨by omega,by omega,ht.1,ht.2.1,by assumption⟩)
    contradiction
  split at hn
  · apply cell_spec.mpr
    exact .inr (.inr (.inl ⟨by assumption,le_of_not_gt fun hh => hn (h.small _ _ hh),
      h.p_all _ _ hn⟩))
  split at hn
  · apply cell_spec.mpr
    exact .inr (.inr (.inr (.inl ⟨by assumption,le_of_not_gt fun hh => hn (h.large _ _ hh),
      h.q_all _ _ hn⟩)))
  split at hn
  · subst r
    exact hd k m (hm rfl) hn
  exact (hn rfl).elim

theorem sheet (h : Raw P Q W f b J) : ∃ T, Sheet T f b := by
  choose! S hs using h.moments
  obtain ⟨D,hd,hg,hc⟩ := tenth h
  let T := collect P Q D J S
  have hp : T 8 = tab P := rfl
  have hq : T 9 = tab Q := rfl
  have hw : T 10 = tab D := rfl
  have hh (r : ℕ) (hr : 0 < r) (hl : r ≤ 7) : T r = trim (S r) r := by
    unfold T
    rw [collect,ite_eq_right (by omega),ite_eq_left hl]
  refine ⟨T,⟨support h hs hc,?_,?_,?_,twelfth h,?_⟩,h.bn,h.jn,h.base,?_,?_,?_,
    P,Q,rfl,rfl⟩
  · intro k m
    rw [hp,hq,← tab_cross,h.uv,tab,entry_monomial]
    exact if_congr ⟨fun ⟨a,b⟩ => ⟨b.symm,a.symm⟩,fun ⟨a,b⟩ => ⟨b.symm,a.symm⟩⟩ rfl rfl
  · intro k m _
    rw [hp,hw,← tab_cross,hd,← map_ofNat (MvPolynomial.C : K →+* Plane K),tab_pad,hq]
  · intro k m hm
    rw [hq,hw,← tab_cross,tab,hg.entry_eq (by omega),← tab,
      ← map_ofNat (MvPolynomial.C : K →+* Plane K),tab_pad,sq,hp]
    simp only [tab_mul,FiveTable.square]
  · intro r hr hr' k m ht
    rw [hh r hr hr',hp]
    exact trimmed h (hs r hr hr') ht
  · intro k; rw [hp,← FiveRows.tab_border,h.first]
  · intro k; rw [hq,← FiveRows.tab_border,h.second]
  intro r hr hr'
  rw [hh r hr hr',trim,ite_eq_left (by unfold precision; omega),(hs r hr hr').base]

end J2.MixedRows
