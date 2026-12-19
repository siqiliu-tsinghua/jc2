module

public import J2.Octuple380.Charts

/-! # Checking the three series which enter the minors -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D I L V W M N Z S E R P Q f g T : K[X]} {i j n m : ℕ}

open Good GD Check.Lanes
local notation "δ" => GD.radial

namespace Test
variable {e : Form.Env K}

abbrev Column := List (List ℕ)

structure Tables where
  base : Column
  approx : Column
  logarithm : Column

namespace Tables

def F (t : Tables) := series 8 t.base
def U (t : Tables) := series 19 t.approx
def H (t : Tables) := series 40 t.logarithm

def test (t : Tables) (p : Chart) :=
  compare 9 t.F p.raw &&
  (t.U 0-1).test 7 &&
  compare 19 (conv (conv t.U t.U) t.U) (seventh t.F) &&
  compare 41 (conv t.F t.H) (conv (radial t.F) t.U) &&
  (9*t.U 19-t.H 19).test 7

variable [CharP K 7] {p : Chart} {t : Tables}

theorem valid (h : p.fits e A B E D) (s : Feasible A B E D) (ht : t.test p = true) :
    Reads e t.F (A^2*B*D^7) ∧
    ∃ U H, Reads e t.U U ∧ Reads e t.H H ∧ Compatible (A^2*B*D^7) U H := by
  simp only [test,Bool.and_eq_true] at ht
  rcases ht with ⟨⟨⟨⟨hf,h₀⟩,hu⟩,hh⟩,hm⟩
  have hf' : Reads e t.F (A^2*B*D^7) := (h.base s).recognize s.degree hf
  obtain ⟨V,dv,hv⟩ := lift e (fun i => cell (t.approx[i]?.getD [])) 19
  obtain ⟨I,_,hi⟩ := lift e (fun i => cell (t.logarithm[i]?.getD [])) 40
  change Reads e t.U V at hv
  change Reads e t.H I at hi
  obtain ⟨U,H,hc⟩ := s.compatible
  refine ⟨hf',V,I,hv,hi,hc.recognize ?_ dv ?_ ?_ ?_⟩
  · rw [← hv,same e h₀,Form.eval_ofNat,Nat.cast_one]
  · rw [show V^3=V*V*V by ring]
    exact ((hv.conv hv).conv hv).agree hf'.seventh hu
  · exact (hf'.conv hi).agree (hf'.radial.conv hv) hh
  have he := same e hm
  rwa [Form.eval_mul,Form.eval_ofNat,hv,hi] at he

end Tables

end Test

end J2.Octuple380
