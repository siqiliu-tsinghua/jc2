module

public import J2.Approx.Terminal
public import J2.Cluster.Focus
public import J2.GD.Positive.Matching

/-! # Propagation of the first power error at a split of arbitrary multiplicity -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q U V : Plane K} {m a b k q n r s c : ℕ}
  {z : K} {f g : Polynomial K}

/-- The two-sided estimate on the next coefficient row does not require
the degree of the approximate root to equal two. -/
theorem PowerRow.descend_grid [CharZero K] [IsAlgClosed K] (h : PowerRow n P q f)
    (hn : 1 < n) (hm : 0 < m) (hp : Starts P (n*m))
    (hb : Bound (inward a b) P (-((a:ℤ)*↑(n*m:ℕ)))) (hb' : 0 < b)
    (ht : a*m < b*q) (hg : g.natDegree = m)
    (hsq : border (focus a b (n*m) P) = g^n) :
    ∃ (u : ℕ) (L : Polynomial K),
      PowerRow n (focus a b (n*m) P) u L ∧
      b*q+a*L.natDegree ≤ u+a*(n*m) ∧ u+a*(n*m) ≤ b*q+a*f.natTrailingDegree ∧
      ∀ j, L.coeff j ≠ 0 → ∃ i, b*i+a*j = u+a*(n*m) := by
  obtain ⟨S,T,he,hd⟩ := h.repr
  have hs := (starts_pow hp he h.pos (by omega)).power_bound hp hm hn hb ⟨T,he⟩ ht.le h.pos
  have ha : (n:ℤ)*-((a:ℤ)*m) = -((a:ℤ)*↑(n*m:ℕ)) := by push_cast; ring
  have hw := hs.pow n
  rw [ha] at hw
  have hh := hb.sub hw
  rw [he] at hh
  obtain ⟨u,W,hu,hW,hl,hd'⟩ := Bound.next_row hh hb' (hd.trans_ne h.nz)
  have grid (j : ℕ) (hj : (border W).coeff j ≠ 0) : ∃ i, b*i+a*j = u+a*(n*m) := by
    have h' := (entry_row W u _).trans_ne hj
    rw [← hu] at h'
    obtain ⟨d,hd,hj'⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr h')
    have hw := hh d hd
    rw [idx_eq_iff,wt_inward,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul] at hj'
    rw [wt_inward,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul] at hw
    refine ⟨d 0,?_⟩
    rw [hj'.2]
    omega
  rw [← he,map_sub,← ha,hs.reindex_pow,ha] at hu
  rw [hd] at hd'
  refine ⟨u,border W,⟨?_,hW,_,_,hu,rfl⟩,hl,hd',grid⟩
  by_contra! hu'
  have hb₀ := congrArg border hu
  unfold focus at hsq
  rw [show u = 0 by omega,pow_zero,one_mul,map_sub,map_pow,hsq] at hb₀
  have hl' : (border W).natDegree < (n-1)*m := by
    rw [show n*m = (n-1)*m+m by rw [← Nat.succ_mul,show (n-1).succ = n by omega],mul_add] at hl
    by_contra! hle
    have := Nat.mul_le_mul_left a hle
    omega
  rw [← hb₀] at hl'
  exact hW (hb₀.symm.trans (sub_eq_zero.mpr (GD.power_unique (by omega) hg hm hl')))

theorem PowerRow.descend [CharZero K] [IsAlgClosed K] (h : PowerRow n P q f)
    (hn : 1 < n) (hm : 0 < m) (hp : Starts P (n*m))
    (hb : Bound (inward a b) P (-((a:ℤ)*↑(n*m:ℕ)))) (hb' : 0 < b)
    (ht : a*m < b*q) (hg : g.natDegree = m)
    (hsq : border (focus a b (n*m) P) = g^n) :
    ∃ (u : ℕ) (L : Polynomial K),
      PowerRow n (focus a b (n*m) P) u L ∧
      b*q+a*L.natDegree ≤ u+a*(n*m) ∧ u+a*(n*m) ≤ b*q+a*f.natTrailingDegree := by
  obtain ⟨u,L,hu,hl,ht',_⟩ := h.descend_grid hn hm hp hb hb' ht hg hsq
  exact ⟨u,L,hu,hl,ht'⟩

/-- A center and its contact order, retaining the translation on error rows. -/
structure PowerContact (n : ℕ) (P : Plane K) (z : K) (k a b : ℕ) (U : Plane K) : Prop where
  start : Starts U k
  bound : Bound (inward a b) U (-((a:ℤ)*k))
  shift : ∀ {q : ℕ} {f : Polynomial K}, PowerRow n P q f → PowerRow n U q (f.comp (X+C z))

theorem Shifts.powerContact {l : ℕ} (path : Shifts r s c l (center z P) Q U V)
    (hp : Starts U k) (hb : Bound (inward a b) U (-((a:ℤ)*k))) :
    PowerContact n P z k a b U :=
  ⟨hp,hb,fun h => (h.at_center _).shifts path⟩

variable [CharZero K] [IsAlgClosed K]

theorem PowerContact.order (e : PowerContact n P z (n*m) a b U)
    (h : PowerRow n P q f) (hn : 1 < n) (hm : 0 < m) (hb : 0 < b) :
    (n-1)*m ≤ f.rootMultiplicity z ∨ a*(n*m) ≤ b*q+a*f.rootMultiplicity z := by
  rw [rootMultiplicity_eq_natTrailingDegree]
  exact (e.shift h).initial_order hn hm e.start e.bound hb

theorem PowerContact.descend (e : PowerContact n P z (n*m) a b U)
    (h : PowerRow n P q f) (hn : 1 < n) (hm : 0 < m) (hb : 0 < b)
    (ht : a*m < b*q) (hg : g.natDegree = m)
    (hsq : border (focus a b (n*m) U) = g^n) :
    ∃ (u : ℕ) (L : Polynomial K), PowerRow n (focus a b (n*m) U) u L ∧
      b*q+a*L.natDegree ≤ u+a*(n*m) ∧ u+a*(n*m) ≤ b*q+a*f.rootMultiplicity z := by
  rw [rootMultiplicity_eq_natTrailingDegree]
  exact (e.shift h).descend hn hm e.start e.bound hb ht hg hsq

/-- A lower bound for every possible new error row lifts any sufficiently
accurate approximation through the split. -/
theorem Approx.focus_lift_grid {l : ℕ} {S : Plane K}
    (hn : 1 < n) (hm : 0 < m) (hp : Starts P (n*m))
    (hb : Bound (inward a b) P (-((a:ℤ)*↑(n*m:ℕ)))) (hb' : 0 < b)
    (ht : a*m < b*q) (hg : g.natDegree = m)
    (hsq : border (focus a b (n*m) P) = g^n) (hd : x K^q ∣ P-S^n)
    (test : ∀ {u : ℕ} {L : Polynomial K}, PowerRow n (focus a b (n*m) P) u L →
      b*q+a*L.natDegree ≤ u+a*(n*m) →
      (∀ j, L.coeff j ≠ 0 → ∃ i, b*i+a*j = u+a*(n*m)) → l ≤ u) :
    ∃ W, x K^l ∣ focus a b (n*m) P-W^n := by
  have hq : 0 < q := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt ht)
  by_cases hz : P-S^n = 0
  · have hs := (starts_pow hp hd.choose_spec (by omega) hn.le).power_bound
      hp hm hn hb hd ht.le (by omega)
    refine ⟨focus a b m S,?_⟩
    rw [sub_eq_zero.mp hz,focus,focus,show -((a:ℤ)*↑(n*m:ℕ)) = n * -((a:ℤ)*m) by
        push_cast; ring,hs.reindex_pow,sub_self]
    exact dvd_zero _
  obtain ⟨i,T,he,hT⟩ := first_nonzero_row hz
  have hi : q ≤ i := by
    by_contra! hlt
    have hh := x_dvd_entry hd hlt
    rw [he] at hh
    exact hT (Polynomial.ext fun j => (entry_row _ _ _).symm.trans (hh j))
  have hr : PowerRow n P i (border T) := ⟨by omega,hT,S,T,he,rfl⟩
  obtain ⟨u,L,hu,h₁,_,grid⟩ := hr.descend_grid hn hm hp hb hb' (ht.trans_le (Nat.mul_le_mul_left b hi))
    hg hsq
  have hl := test hu ((Nat.add_le_add_right (Nat.mul_le_mul_left b hi) _).trans h₁) grid
  obtain ⟨W,V,hW,_⟩ := hu.repr
  exact ⟨W,(pow_dvd_pow _ hl).trans ⟨V,hW⟩⟩

theorem Approx.focus_lift {l : ℕ} {S : Plane K}
    (hn : 1 < n) (hm : 0 < m) (hp : Starts P (n*m))
    (hb : Bound (inward a b) P (-((a:ℤ)*↑(n*m:ℕ)))) (hb' : 0 < b)
    (ht : a*m < b*q) (hg : g.natDegree = m)
    (hsq : border (focus a b (n*m) P) = g^n) (hd : x K^q ∣ P-S^n)
    (test : ∀ {u : ℕ} {L : Polynomial K}, PowerRow n (focus a b (n*m) P) u L →
      b*q+a*L.natDegree ≤ u+a*(n*m) → l ≤ u) :
    ∃ W, x K^l ∣ focus a b (n*m) P-W^n :=
  Approx.focus_lift_grid hn hm hp hb hb' ht hg hsq hd (fun h le _ => test h le)

end J2
