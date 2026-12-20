module

public import J2.Small360.Transform

/-! # The fivefold choices after comparing two stopping ratios -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

open Cluster Opposite
variable {K : Type*} [Field K] {P Q U V H T : Plane K} {z J : K} {f L : K[X]}
    {a b d e k m n i v M B D c r s : ℕ}

def Position (D c : ℕ) : Prop :=
  D = 20 ∧ c = 9 ∨ D = 20 ∧ c = 13 ∨ D = 45 ∧ c = 15 ∨ D = 10 ∧ c = 5

theorem Position.grid (h : Position D c) :
    ¬ Sieve.gridEnd 2 3 D c 0 1 5 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem Position.choice (h : Position D c) {xs : List ℕ}
    (hl : (⟨a,b,d,e,i,xs⟩ : Choice) ∈ live 2 3 D c 5 0 1 5) :
    ¬ d ∣ e ∧ (5*e = 4*d →
      (D = 20 ∧ c = 13 ∧ a = 1 ∧ b = 1 ∧ d = 15 ∧ e = 12 ∨
       D = 45 ∧ c = 15 ∧ a = 7 ∧ b = 1 ∧ d = 10 ∧ e = 8 ∨
       D = 10 ∧ c = 5 ∧ a = 1 ∧ b = 1 ∧ d = 5 ∧ e = 4)) := by
  have hh : ∀ t ∈ live 2 3 D c 5 0 1 5, ¬ t.d ∣ t.e ∧ (5*t.e = 4*t.d →
      (D = 20 ∧ c = 13 ∧ t.a = 1 ∧ t.b = 1 ∧ t.d = 15 ∧ t.e = 12 ∨
       D = 45 ∧ c = 15 ∧ t.a = 7 ∧ t.b = 1 ∧ t.d = 10 ∧ t.e = 8 ∨
       D = 10 ∧ c = 5 ∧ t.a = 1 ∧ t.b = 1 ∧ t.d = 5 ∧ t.e = 4)) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  exact hh _ hl

variable [CharZero K] [IsAlgClosed K]

theorem finish_ray {A C : ℤ} (h : Ray P A C f)
    (g : Chart P Q 2 3 D c k) (ha : A = ↑(2*D:ℕ)) (hc : C = c) (hf : f = border P) :
    h.Final := by
  subst A C f
  obtain ⟨u,hu,he⟩ := g.equation
  have hb := g.bound
  exact h.start rfl g.first.ne hu (by omega) he

theorem equal_ratios {A C : ℤ} (h t : Ray P A C f)
    (hs : h.Final) (ts : t.Final)
    (hw : 5*h.d = 2*h.A) (hz : h.p.rootMultiplicity 0 = 2)
    (tn : ¬ t.A ∣ t.d*2) (td : t.p.natDegree = 10)
    (tp : ∀ z : K, 2 ∣ t.p.rootMultiplicity z) : 5*t.d = 2*t.A := by
  have hp := h.pos
  rcases lt_trichotomy (t.d*h.A) (h.d*t.A) with h₁|h₁|h₁
  · obtain ⟨z,hz⟩ := IsAlgClosed.exists_root t.p (by rw [degree_eq_natDegree (t.row.ne t.bp),td]; decide)
    have hm := (rootMultiplicity_pos (t.row.ne t.bp)).2 hz
    have hle := order_le_degree t.p z
    have hn := t.mixed z
    obtain ⟨m,he⟩ := tp z
    obtain ⟨b,hb⟩ := h.divides t hs h₁ z
    have hc : 2*(t.p.rootMultiplicity z:ℤ) = 5*b := by
      apply mul_left_cancel₀ hp.ne'
      linear_combination 5*hb - (t.p.rootMultiplicity z:ℤ)*hw
    omega
  · apply mul_left_cancel₀ hp.ne'
    linear_combination 5*h₁ + t.A*hw
  · have hh := t.divides h ts h₁ 0
    rw [hz] at hh
    exact (tn (by exact_mod_cast hh)).elim

end J2.Small360
