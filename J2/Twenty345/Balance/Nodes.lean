module

public import J2.Twenty345.Balance.Quart

/-! # The triple root polynomial is the central quintic -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R B U V : Plane K} {J z w : K} {f A D : K[X]} {T : ℕ → Plane K}
    {i j n k d N : ℕ} {M : ℕ → K[X]} {I H : Fin 3 → ℕ} {c : ℤ}
variable {o : Bud K} {G H' S : Plane K} {v t : K}
open MvPolynomial renaming C → mc
variable {a b u p q r : K} {F W L : K[X]} {α : K → K}
variable {g : Window P Q R f J 3} {l : K}

section
omit [CharZero K] [IsAlgClosed K]
theorem borderZ (o : Bud K) : border o.Z = X-C o.s := by simp [Bud.Z]
theorem borderV (o : Bud K) (t : K) : border (o.quad t) = (X-C o.s)^2-C t := by
  rw [Bud.quad,map_sub,map_pow,borderZ,border_along]
  simp [Bud.poly]

private theorem subtract_const (h : F.Monic) (hd : F.natDegree = n) (hn : 0 < n) (z : K) :
    (F-C z).Monic ∧ (F-C z).natDegree = n := by
  have hh : (C z).natDegree < F.natDegree := by rw [natDegree_C,hd];exact hn
  exact ⟨h.sub_of_left (degree_lt_degree hh),(natDegree_sub_eq_left_of_natDegree_lt hh).trans hd⟩

theorem quart_degree (o : Bud K) (t b : K) :
    (border (quart o t b)).Monic ∧ (border (quart o t b)).natDegree = 4 := by
  rw [quart,map_sub,map_pow,borderV,border_C]
  obtain ⟨h,h'⟩ := subtract_const ((monic_X_sub_C o.s).pow 2) (n := 2) (by simp) (by decide) t
  exact subtract_const (h.pow 2) (by rw [natDegree_pow,h']) (by decide) _

theorem quint_degree (o : Bud K) (t b p u : K) :
    (border (quint o t b p u)).Monic ∧ (border (quint o t b p u)).natDegree = 5 := by
  rw [quint,map_sub,map_mul,map_sub,borderZ,border_C,border_C]
  obtain ⟨h,h'⟩ := subtract_const (monic_X_sub_C o.s) (n := 1) (by simp) (by decide) u
  obtain ⟨h₁,h₂⟩ := quart_degree o t b
  exact subtract_const (h.mul h₁) (by rw [h.natDegree_mul h₁,h',h₂]) (by decide) _
end

namespace Panel
variable (h : Panel g o t b p q l)
include h

theorem pn (hr : Record P Q f J α) : p ≠ 0 := by
  intro he
  have hz : g.Against o (quart o t b) 5 := by
    intro j hj
    rw [h.quartic _ (by omega),he,map_zero,ite_eq_right (show j ≠ 5 by omega),ite_self]
  obtain ⟨hm,hd⟩ := quart_degree o t b
  have := natDegree_le_of_dvd (g.divides hz hr) hm.ne_zero
  rw [hd,nodes_degree,g.toInput.profile.1] at this
  contradiction

theorem polynomial (hr : Record P Q f J α) (hu : q = u*p) :
    nodes (group f 3) = border (quint o t b p u) := by
  obtain ⟨hm,hd⟩ := quint_degree o t b p u
  exact (eq_of_monic_of_dvd_of_natDegree_le (nodes_monic _) hm
    (g.divides (h.against5 hu) hr) (by rw [hd,nodes_degree,g.toInput.profile.1])).symm

end Panel

end J2.Twenty345.Reverse
