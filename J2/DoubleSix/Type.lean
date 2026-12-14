module

public import J2.DoubleSix.Collect

/-! # Distinguishing the two possible cubic covers of a triple point -/

@[expose] public section
noncomputable section
namespace J2.DoubleSix
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}

open Opposite

/-- The two possible widths of a triple root after the integral split. -/
def Sees (P Q : Plane K) (p i : ℕ) : Prop :=
  ∀ {G : Plane K} {v : K}, Value P (G*Q^p) 6 256 i v → (v = 0 ↔ (border G).eval 0 = 0)

def Late (P Q : Plane K) : Prop :=
  (∀ {G : Plane K} {v : K}, Value P (G*Q^1) 6 256 16 v → v = 0) ∧ Sees P Q 3 88

variable [CharZero K] [IsAlgClosed K]

theorem stage {u x : ℕ} {L : K[X]}
    (h : Chart U V 2 3 12 6 3) (t : Tie U V 2 3 3 u 3)
    (c : Cut 2 3 12 6 3 u 3 D k) (s : Split U V H 2 3 3 u 3)
    (ho : Orbits (GD.unitLeading (col H)) L 3 0) (hl : masses L = [1])
    (hk : D < k*1) (hx : x*x ≡ 1 [MOD 3]) (hu : 3 ∣ u+x)
    (he : j ≡ x [MOD 3]) (hi : j+(u*(0+p*(3*3))) = 3*i+u*(2*3-1))
    (hn : u*(2*3)+(u*(0+p*(3*3))+100) ≤ 3*256) (hj : j < 100)
    (path : Shifts 2 3 6 3 P Q U V) (hv : Value P (G*Q^p) 6 256 i v) :
    ∃ (A B W : Plane K) (z w : K), Chart (center z A) (center z B) 2 3 D k 1 ∧
      Value (center z A) (center z (W*B^p)) 2 100 j w ∧
      3*w = v ∧ (border W).eval z = (border G).eval 0 := by
  obtain ⟨R,hr,hR⟩ := carry hv (by decide) path
  have hr' : Bound (inward u 3) R (-((u:ℤ)*↑(0:ℕ))) := by simpa using nonpos R u 3
  obtain ⟨ht,hc⟩ := hr.next_weight (M := 100) (u := x) (F := 0)
    (by decide) t.ap t.bp t.first t.second hr' hi hn
  have hd : 3 ∣ u*(0+p*(3*3))+0 := by
    rw [add_zero,zero_add]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by decide) _) _
  obtain ⟨z,w,hz,hw,hv⟩ := simple_cycle s t ho hl ht hj (hc hu hd) hx hu he
  refine ⟨_,_,_,z,w,?_,hw,hv,?_⟩
  · exact h.child t c s z hz hk
  have he' : border (focus u 3 0 R) = C ((border R).eval 0) := by
    simpa only [initialCol,focus,center,map_zero,add_zero,subst_id,AlgHom.id_apply] using
      (initial_unit (z := 0) R t.ap t.bp)
  rw [he',eval_C,hR]

theorem alternatives (h : Chart P Q 2 3 12 6 3) :
    Sees P Q 1 16 ∨ Late P Q := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t c hlt s hm
  have ht : live 2 3 12 6 3 0 1 3 =
      [⟨10,3,6,8,0,[1]⟩,⟨11,3,3,7,0,[1]⟩] := by decide +kernel
  simp only [ht,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hL
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ | ⟨rfl,rfl,rfl,rfl,h₀,hl⟩
  · rw [h₀] at ho
    right
    constructor
    · intro G v hv
      obtain ⟨_,_,_,_,_,hs,hw,rfl,_⟩ := stage g t c s ho hl (by decide)
        (x := 2) (by decide) (by decide) (j := 8) (by decide) rfl (by decide) (by decide) path hv
      rw [early hs hw,mul_zero]
    intro G v hv
    obtain ⟨_,_,_,_,_,hs,hw,rfl,hg⟩ := stage g t c s ho hl (by decide)
      (x := 2) (by decide) (by decide) (j := 44) (by decide) rfl (by decide) (by decide) path hv
    rw [← hg,← slow hs hw,mul_eq_zero,or_iff_right (by norm_num : (3:K) ≠ 0)]
  rw [h₀] at ho
  left
  intro G v hv
  obtain ⟨_,_,_,_,_,hs,hw,rfl,hg⟩ := stage g t c s ho hl (by decide)
    (x := 1) (by decide) (by decide) (j := 4) (by decide) rfl (by decide) (by decide) path hv
  rw [← hg,← fast hs hw,mul_eq_zero,or_iff_right (by norm_num : (3:K) ≠ 0)]

end J2.DoubleSix
