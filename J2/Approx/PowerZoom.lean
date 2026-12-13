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
theorem PowerRow.descend [CharZero K] [IsAlgClosed K] (h : PowerRow n P q f)
    (hn : 1 < n) (hm : 0 < m) (hp : Starts P (n*m))
    (hb : Bound (inward a b) P (-((a:ℤ)*↑(n*m:ℕ)))) (hb' : 0 < b)
    (ht : a*m < b*q) (hg : g.natDegree = m)
    (hsq : border (focus a b (n*m) P) = g^n) :
    ∃ (u : ℕ) (L : Polynomial K),
      PowerRow n (focus a b (n*m) P) u L ∧
      b*q+a*L.natDegree ≤ u+a*(n*m) ∧ u+a*(n*m) ≤ b*q+a*f.natTrailingDegree := by
  obtain ⟨S,T,he,hd⟩ := h.repr
  have hs := (starts_pow hp he h.pos (by omega)).power_bound hp hm hn hb ⟨T,he⟩ ht.le h.pos
  have ha : (n:ℤ)*-((a:ℤ)*m) = -((a:ℤ)*↑(n*m:ℕ)) := by push_cast; ring
  have hw := hs.pow n
  rw [ha] at hw
  have hh := hb.sub hw
  rw [he] at hh
  obtain ⟨u,W,hu,hW,hl,hd'⟩ := Bound.next_row hh hb' (hd.trans_ne h.nz)
  rw [← he,map_sub,← ha,hs.reindex_pow,ha] at hu
  rw [hd] at hd'
  refine ⟨u,border W,⟨?_,hW,_,_,hu,rfl⟩,hl,hd'⟩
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

end J2
