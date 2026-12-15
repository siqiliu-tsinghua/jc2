module

public import J2.DoubleSeven.Group

/-! # From bounds at every diagonal group to a vanishing weighted moment -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}
variable {r t : ℕ} {G : Plane K}

def Vanishes (P Q G : Plane K) (r : ℕ) : Prop :=
  ∃ j T, Table P (G*Q) T 40 (j+60) 1 ∧ entry T (4+r) 39 = 0

theorem Outer.vanishes (h : Outer P Q R f J) (hg : Bound (dir 1 1) G j) (hr : r ≤ 3)
    (hc : ∀ (z : K) (k : ℕ), 0 < k → (rim P).rootMultiplicity z = k →
      ∃ l t p, DiagonalGroup (J2.tilt z P) k l t p ∧ Test z p G j ((r:ℤ)+t)) :
    Vanishes P Q G r := by
  have hp : Bound (dir 1 (↑(1:ℕ))) P (↑(40:ℕ)*(↑(1:ℕ):ℤ)) := by simpa using h.boundP
  have hq : Bound (dir 1 (↑(1:ℕ))) Q (↑(60:ℕ)*(↑(1:ℕ):ℤ)) := by simpa using h.boundQ
  obtain ⟨_,s⟩ := table h.table.monic (by decide) (by decide) hp hq
  obtain ⟨T,u⟩ := table h.table.monic (by decide) (by decide) hp (n := j+60)
    (Q := G*Q) (by simpa using hg.mul h.boundQ)
  refine ⟨j,T,u,?_⟩
  by_contra hn
  let i := 17+j-r
  have hi : i+r = 17+j := by unfold i; omega
  have hs : Source (rev P) (invert 1 60 Q) 32 48 (-2) := by
    simpa [rev,invert] using s.source (E' := 32) (F' := 48) h.source (by decide) rfl rfl
  have hn' : entry (invert 1 (j+60) T) i 39 ≠ 0 := by
    rw [u.reverse_entry (i := 4+r) (by omega)]
    exact hn
  have hu := u.reverse (i+65)
  have hx : invert 1 (j+60) (G*Q) = reindex (dir 1 1) j 1 G * invert 1 60 Q := by
    simp only [invert,Nat.cast_one,mul_one,Nat.cast_add]
    exact hg.reindex_mul h.boundQ _
  rw [hx,show invert 1 40 P = rev P by simp [invert,rev]] at hu
  obtain ⟨z,k,A,D,hk,_,hz,hv,he,hw⟩ := hu.pole (by decide) (by omega : i < i+65) hn'
  rw [h.border_rev] at hz
  obtain ⟨l,t,p,g,hg'⟩ := hc z k hk hz
  have hh := hs.centered z
  rw [rev_shift h.boundP] at hh
  rw [rev_shift h.boundP,map_mul] at hv
  exact g.kill (h.shift z).boundP hk hg' hi (by omega) hv he hw hh

/-- Two diagonal groups of sizes sixteen and twenty-four, the latter
translated to zero. -/
structure Pair (P Q R : Plane K) (f : K[X]) (J e c : K) (p : K[X]) : Prop extends
    Outer P Q R f J where
  slope_ne : e ≠ 0
  slope_order : (rim P).rootMultiplicity e = 16
  origin : (rim P).rootMultiplicity 0 = 24
  small_group : DiagonalGroup (J2.tilt e P) 16 24 0 (X-C c)
  big_group : DiagonalGroup P 24 16 0 p
  monic_cubic : p.Monic
  degree_cubic : p.natDegree = 3

theorem Outer.pair (h : Outer P Q R f J) (h₀ : (rim P).rootMultiplicity 0 = 16)
    (hz : (rim P).rootMultiplicity z = 24) :
    ∃ e c p, Pair (J2.tilt z P) (J2.tilt z Q) (J2.tilt z R) f J e c p := by
  have g := h.shift z
  have ht := (h.rim_shift z).trans hz
  have hl : (rim (J2.tilt z P)).rootMultiplicity (-z) = 16 := by
    rw [← g.rim_shift,J2.tilt_add,neg_add_cancel,J2.tilt_zero,h₀]
  obtain ⟨c,hc⟩ := h.line h₀ (t := 0) (l := 24) (by decide) rfl
  obtain ⟨p,hp,hd,hb⟩ := g.large_group ht (h.reaches h₀ hz)
  refine ⟨-z,c,p,g,neg_ne_zero.mpr (fun he => by subst z; omega),hl,ht,?_,hb,hp,hd⟩
  rwa [J2.tilt_add,neg_add_cancel,J2.tilt_zero]

theorem Pair.zero (h : Pair P Q R f J a c p) (hr : r ≤ 3)
    (h₁ : Test a (X-C c) G j r) (h₂ : Test 0 p G j r) : Vanishes P Q G r := by
  apply h.vanishes h₁.bound hr
  intro z k hk ho
  by_cases hz : z = a
  · subst z
    rw [h.slope_order] at ho
    subst k
    exact ⟨_,_,_,h.small_group,by simpa⟩
  have h₀ : z = 0 := by
    by_contra h₀
    have hh := three_orders (show rim P ≠ 0 from h.top.faceCol_ne (by decide)) h₀ hz h.slope_ne.symm
    rw [ho,h.origin,h.slope_order,h.degree_rim] at hh
    omega
  subst z
  rw [h.origin] at ho
  subst k
  rw [J2.tilt_zero]
  exact ⟨_,_,_,h.big_group,by simpa⟩

/-- All products of the two adapted probes and a power of y subject
to the two linear inequalities. -/
theorem Pair.tests (h : Pair P Q R f J a c p) (hr : r ≤ 3)
    (hs : i+3*n ≤ r+m) (hb : m ≤ r+n) :
    Vanishes P Q (y K^i*probe a (X-C c)^m*vertical p^n) r := by
  have hd : (X-C c).natDegree = 1 := natDegree_X_sub_C _
  have hf : probe 0 (X : K[X]) = y K := by simp [probe]
  have hp : probe 0 p = vertical p := by simp [probe]
  rw [← hf,← hp]
  apply h.zero (j := i*1+m*1+n*3) hr
  · have h₀ := free (z := a) (p := X-C c) (probe_bound 0 (natDegree_X (R := K)))
    have h₁ := meet a hd
    have h₂ := free (z := a) (p := X-C c) (probe_bound 0 h.degree_cubic)
    exact (((h₀.pow i).mul (h₁.pow m)).mul (h₂.pow n)).mono (by omega)
  · have h₀ := approach (q := p) 0 (natDegree_X (R := K))
    have h₁ := free (z := 0) (p := p) (probe_bound a hd)
    have h₂ := meet 0 h.degree_cubic
    exact (((h₀.pow i).mul (h₁.pow m)).mul (h₂.pow n)).mono (by omega)

end J2.DoubleSeven
