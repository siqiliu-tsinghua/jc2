module

public import J2.Approx.Doubles
public import J2.Poles.Unit
public import J2.Cover.Orbit
public import J2.Path.Crossing

/-! # A finite test for full double-root configurations, including cyclic covers -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
    {z : K} {g M D u v c a : ℕ}

def Sieve.doubleTest (g M D u v c a : ℕ) : Bool :=
  decide (D+v*g = D*(u+v) ∧ 1 < c ∧ c < D ∧ D < c*2 ∧ Nat.Coprime D c ∧
      5*D = 3*a+c ∧ a.Coprime 3) &&
    !Sieve.children 2 3 D c 2 (Sieve.survives 2 3 2) &&
    !GD.lightTestBefore (2*D) c 2 (a+1) &&
    ((Sieve.Edge.mk M D u v D c 2).corners 2 3).all (fun p => p.2.all (· ≤ 2))

theorem Branch.no_doubles (h : Branch P Q H z g 2 3 M D u v D c 2)
    (ht : doubleTest g M D u v c a = true) : False := by
  simp only [doubleTest,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true] at ht
  obtain ⟨⟨⟨⟨he,hc,hl,hh,hd,heq,hco⟩,hs⟩,hw⟩,hm⟩ := ht
  obtain ⟨L,_,ho,hz⟩ := h.positions
  have hr := hm _ (h.corners ho hz)
  have hL := h.column_positions ho
  obtain ⟨x,hx,hx',_⟩ := Cover.orbit h
  obtain ⟨U,V,R,J,hu,_,_⟩ := Cover.full h rfl he
  have ht₀ := Cover.positive_zero h
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 := by
    by_contra hn
    have := Nat.mul_le_mul_left c (show 2 ≤ (GD.unitLeading (col H)).rootMultiplicity 0 by omega)
    omega
  have step (i : ℕ) (h₁ : (↑(2*D:ℕ):ℤ) ∣ (↑(3*D:ℕ):ℤ)*i)
      (h₂ : (↑(2*D:ℕ):ℤ) ∣ (c:ℤ)*i) : 2*D ∣ i := by
    have h₁' : 2*D ∣ 3*D*i := by exact_mod_cast h₁
    have h₂' : 2*D ∣ c*i := by exact_mod_cast h₂
    rw [mul_right_comm] at h₁'
    obtain ⟨j,rfl⟩ := (show Nat.Coprime 2 3 by decide).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_right h.edge.dp h₁')
    rw [mul_left_comm] at h₂'
    exact Nat.mul_dvd_mul_left 2 (hd.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by decide) h₂'))
  obtain ⟨U',V',R',g'⟩ := hu.unit (by have := h.edge.pos; omega) hc ht₀.1 (by omega) step
  apply g'.doubles hl hh heq hco hs hw h₀ (hx' x rfl)
  intro w
  by_cases hn : w = 0
  · rw [hn,h₀]; decide
  rw [hL.order hn]
  by_contra! hgt
  have hx'' := hr _ ((Opposite.masses_mem L).mpr
    ⟨_,(GD.root_mem hL.ne).mpr (Nat.zero_lt_of_lt hgt),rfl⟩)
  exact hgt.not_ge hx''

end J2
