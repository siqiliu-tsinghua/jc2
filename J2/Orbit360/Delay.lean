module

public import J2.Orbit360.Ternary

/-! # Distinguishing the two possible delays by two consecutive coefficients -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


variable [CharZero K] [IsAlgClosed K]

def Sees (P Q : Plane K) (i : ℕ) : Prop :=
  ∀ {G : Plane K} {v : K}, Value (P^2) (G*Q^2) 18 512 i v → (v = 0 ↔ (border G).eval 0 = 0)

def Late (P Q : Plane K) : Prop :=
  (∀ {G : Plane K} {v : K}, Value (P^2) (G*Q^2) 18 512 28 v → v = 0) ∧ Sees P Q 29

theorem early (h : Chart P Q 3 4 6 8 1)
    (hv : Value (P^2) (G*Q^2) 6 100 14 v) : v = 0 := by
  obtain ⟨U,V,path,_,t⟩ := h.forced (by decide +kernel)
    (by decide : Nat.Coprime 17 3) rfl
  obtain ⟨W,hw,_⟩ := carry_power hv (by decide) path
  have hg : Bound (inward 17 3) W (-((↑(17:ℕ):ℤ)*↑(0:ℕ))) := by simpa using nonpos W 17 3
  exact hw.early (by decide) t.ap t.bp (t.first.inward_power 2)
    (hg.initial_mul (t.second.inward_power 2)).1 (by decide) (by decide)

theorem alternatives (h : Chart P Q 3 4 12 6 3) :
    Sees P Q 28 ∨ Late P Q := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t c hlt s hm
  have ht : live 3 4 12 6 3 0 1 3 =
      [⟨10,3,6,8,0,[1]⟩,⟨11,3,3,7,0,[1]⟩] := by decide +kernel
  simp only [ht,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hL
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ | ⟨rfl,rfl,rfl,rfl,h₀,hl⟩
  · rw [h₀] at ho
    right
    constructor
    · intro G v hv
      obtain ⟨_,_,_,_,hs,hw,rfl,_⟩ := stage g t c s ho hl (by decide)
        (x := 2) (by decide) (by decide) (j := 14) (by decide) rfl (by decide) (by decide) path hv
      rw [early hs hw,mul_zero]
    intro G v hv
    obtain ⟨_,_,_,_,hs,hw,rfl,hg⟩ := stage g t c s ho hl (by decide)
      (x := 2) (by decide) (by decide) (j := 17) (by decide) rfl (by decide) (by decide) path hv
    have he := detect square hs (by decide) (by decide +kernel) (a := 17)
      (by decide) rfl (d := 1) rfl (by decide) rfl (by decide) hw
    rw [← hg,← he,mul_eq_zero,or_iff_right (by norm_num : (3:K) ≠ 0)]
  rw [h₀] at ho
  left
  intro G v hv
  obtain ⟨_,_,_,_,hs,hw,rfl,hg⟩ := stage g t c s ho hl (by decide)
    (x := 1) (by decide) (by decide) (j := 7) (by decide) rfl (by decide) (by decide) path hv
  have he := detect square hs (by decide) (by decide +kernel) (a := 7)
    (by decide) rfl (d := 2) rfl (by decide) rfl (by decide) hw
  rw [← hg,← he,mul_eq_zero,or_iff_right (by norm_num : (3:K) ≠ 0)]

end J2.Orbit360
