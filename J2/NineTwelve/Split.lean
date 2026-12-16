module

public import J2.CoupledNines.Resolved

/-! # A triple column root and the common row force the five-sevenths split -/

@[expose] public section
noncomputable section
namespace J2.NineTwelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}



theorem options : live 2 3 12 3 3 0 1 12 =
    [⟨1,3,24,8,6,[2]⟩,⟨1,3,24,8,0,[4]⟩,⟨5,7,24,16,5,[1]⟩] := by
  decide +kernel

theorem filtered (i : Fin 58) :
    ((live 2 3 12 3 3 0 1 12).filter (compatible 2 3 12 i.val)).all
      (fun w => decide ((i.val < 57 → 12 ∣ i.val*3 ∧ ¬12 ∣ i.val) →
        i.val = 52 ∧ w = ⟨5,7,24,16,5,[1]⟩)) = true := by
  rw [options]
  revert i
  decide +kernel

variable [CharZero K] [IsAlgClosed K]

theorem force (h : Face 2 3 12 3 24 P Q f J)
    (hz : f.rootMultiplicity z = 12) (h₃ : f.rootMultiplicity t = 3)
    (hi : Index 2 3 12 57 P Q f i) :
    i = 52 ∧ ∃ U V H : Plane K, ∃ L : K[X],
      Shifts 2 3 3 12 (center z P) (center z Q) U V ∧ Chart U V 2 3 12 3 12 ∧
      Tie U V 2 3 12 5 7 ∧ Cut 2 3 12 3 12 5 7 24 16 ∧ Split U V H 2 3 12 5 7 ∧
      (col H).rootMultiplicity 0 = 5 ∧ Orbits (GD.unitLeading (col H)) L 7 5 ∧
      Opposite.masses L = [1] := by
  have hp : Parent (center z P) 2 12 (GD.common 12 [3]) := by
    refine Cluster.index h.monic.ne_zero (by decide) one_ne_zero z ?_ ?_
    · rw [border_center,h.first,pow_comp,map_one,one_mul]
    intro l hl
    simp only [List.mem_singleton] at hl
    exact ⟨t,h₃.trans hl.symm⟩
  obtain ⟨U,V,H,a,b,d,e,L,path,g,tie,c,s,ho,hl⟩ :=
    hi.choices hz (h.chart hz (by decide)) hp (by decide +kernel)
  have hu := of_decide_eq_true (List.all_eq_true.mp
    (filtered ⟨i,Nat.lt_succ_of_le hi.bound⟩) _ hl)
  obtain ⟨he,hw⟩ := hu (fun ht => ⟨by simpa only [h₃] using hi.dvd ht t,hi.primitive ht⟩)
  rw [Choice.mk.injEq] at hw
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl'⟩ := hw
  rw [h₀] at ho
  exact ⟨he,U,V,H,L,path,g,tie,c,s,h₀,ho,hl'⟩

end J2.NineTwelve
