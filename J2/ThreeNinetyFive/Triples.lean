module

public import J2.ThreeNinetyFive.TripleClock

/-! # Eliminating the cubic clock on the eighth path -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyFive.Triples
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {F L W S T : K[X]} {x y z a b c d u v J w : K}

open scoped Classical

omit [IsAlgClosed K] [CharZero K] in
theorem repeat_color (ha : a = u ∨ a = 6*u) (hb : b = u ∨ b = 6*u)
    (hc : c = u ∨ c = 6*u) : a = b ∨ a = c ∨ b = c := by
  rcases ha with rfl|rfl <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;> simp [hb,hc]

omit [IsAlgClosed K] in
theorem clash {T₀ : Finset K} (hc : T₀.card = 3)
    (hl : L.natDegree = 3) (hw : W.natDegree = 3)
    (he : Relation (nodes T₀) L W = 1) (hu : u ≠ 0)
    (h : ∀ x ∈ T₀, ∃ c, (c = u ∨ c = 6*u) ∧ W.eval x = c*L.eval x) : False := by
  obtain ⟨x,y,z,hxy,hxz,hyz,ht⟩ := Finset.card_eq_three.mp hc
  obtain ⟨a,ha,hx⟩ := h x (by simp [ht])
  obtain ⟨b,hb,hy⟩ := h y (by simp [ht])
  obtain ⟨c,hc,hz⟩ := h z (by simp [ht])
  have hL : nodes T₀ = (X-C x)*(X-C y)*(X-C z) := by
    rw [ht]; simp [nodes,hxy,hxz,hyz,mul_assoc]
  rw [hL] at he
  rcases repeat_color ha hb hc with rfl|rfl|rfl
  · exact pair he hl.le hw.le hxy hx hy hz hu ha hc
  · rw [mul_right_comm] at he
    exact pair he hl.le hw.le hxz hx hz hy hu ha hb
  rw [mul_assoc,mul_comm (X-C x)] at he
  exact pair he hl.le hw.le hyz hy hz hx hu hb ha

end J2.ThreeNinetyFive.Triples

namespace J2.ThreeNinetyFive
open Polynomial Residue Poles Triples
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem track8 (g : Routed P Q H z 5 7 44 12 44 12 4 1 4 3 3 ⟨44,4,[]⟩) : False := by
  have e : Direct.Grid 5 7 4 3 3 9 7 1 1 1 50 9 := by
    constructor <;> decide +kernel
  have w : Direct.Window 5 7 4 3 12 5 1 1 50 9 1 2 := by
    constructor <;> decide
  obtain ⟨J,p,h⟩ := Direct.witness_at g.toBranch rfl e w (by decide) (by decide) (by decide +kernel)
  have hl := Direct.limits g.toBranch (l:=1) (by decide) (by decide +kernel)
  obtain ⟨hc,L,W,u,hd,hw,he,hu,hv⟩ := ratios h hl
  exact clash hc hd hw he hu hv

end J2.ThreeNinetyFive
