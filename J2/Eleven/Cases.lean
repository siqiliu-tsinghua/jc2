module

public import J2.Eleven.Outer
public import J2.Poles.FourCases
public import J2.Moment.Turn

/-! # Three regular outer centers and the conjugate pair -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven
open Good

variable {K : Type*} [Field K] {f g l : Polynomial K} {P Q R : Plane K} {J z : K} {γ s k a : ℕ}
open Residue Poles Light

def placed (s m : ℕ) (p : Polynomial K) (P : Plane K) :=
  subst (x K) (y K+along p) (reindex (dir s 1) m 1 P)

structure Regular (P Q : Plane K) : Prop where
  first : Moment.Box P 9 36
  second : Moment.Box Q 12 48
  origin : (Level (dir 4 1) P 36 ∧ Level (dir 4 1) Q 48) ∨
    ∃ (s a : ℕ) (p : Polynomial K), 0 < s ∧ 0 < a ∧ s+a = 4 ∧ p.eval 0 ≠ 0 ∧
      Level (dir s 1) P 36 ∧ Level (dir s 1) Q 48 ∧
      Deep a (a*9) (placed s 36 p P) ∧ Deep a (a*12) (placed s 48 p Q)

namespace Data
variable [CharZero K] [IsAlgClosed K] (h : Data γ P Q R f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem placed_eq (hp : Level (dir s 1) P 36) (hq : Level (dir s 1) Q 48)
    (p : Polynomial K) :
    localJac (36-s*9) (48-s*12) (placed s 36 p P) (placed s 48 p Q) =
      MvPolynomial.C (-(s:K)*J)*x K^((83:ℤ)-s*19).toNat := by
  have hw : inward (-1) (-(s:ℤ)) = dir s 1 := by ext i; fin_cases i <;> simp
  have hu : Bound (inward (-1) (-(s:ℤ))) P 36 := by rw [hw]; simpa [Level] using hp
  have hv : Bound (inward (-1) (-(s:ℤ))) Q 48 := by rw [hw]; simpa [Level] using hq
  have he := inward_source (E := 9) (F := 12) (n := 19) hu hv h.equation
  rw [hw,neg_mul,neg_mul,neg_add_eq_sub,neg_add_eq_sub] at he
  norm_num at he
  rw [placed,placed,localJac_subst_y]
  push_cast
  rw [he]
  simp [y,along_dy,sub_eq_add_neg]

theorem partner {p : Polynomial K} (hs : 0 < s) (ha : 0 < a)
    (hp : Level (dir s 1) P 36) (hq : Level (dir s 1) Q 48)
    (hord : (faceCol (dir s 1) 36 P).rootMultiplicity (p.eval 0) = 3*k)
    (hk : 0 < k) (he : s*3+a*k = 12)
    (hb : Deep a (a*(3*k)) (placed s 36 p P)) :
    Deep a (a*(4*k)) (placed s 48 p Q) := by
  have ht : Top (dir s 1) P 36 :=
    top_of_mem (by simpa [Level] using hp) h.outer.2.vertex (by simp [wt_idx])
  let v : Arc K := ⟨s,a,1,y K+along p,p.eval 0,by omega,by omega,by decide,
    by simp [border_along],by simp [along_dy,y]⟩
  have hv : Starts (placed s 36 p P) (3*k) := by
    rw [← hord]; exact v.starts ht
  have he' : (s:ℤ)*3+a*k = 12 := by exact_mod_cast he
  have hF : (48:ℤ)-s*12 = ↑(a*(4*k):ℕ) := by
    push_cast
    linear_combination -4*he'
  have hx := Arc.counterpart hv (by omega)
    (show (36:ℤ)-s*9 = a*(↑(3*k:ℕ)) by push_cast; linear_combination -3*he')
    ha (h.placed_eq hp hq p) (by omega)
    (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hs.ne')) h.jn) hb
  rw [hF] at hx
  exact hx

theorem regular (hγ : 0 < γ) (hp : Level (dir 1 1) P 36) (hb : Bound (axis 0) P 9) :
    Regular P Q := by
  have hq := h.paired hb
  refine ⟨⟨hb,h.table.monic.bound⟩,⟨hq,h.table.second.axis_of_level (by omega)⟩,?_⟩
  rcases (h.witness hγ).four_origin rfl hp hb with hl|⟨s,z,hs,hu,hz,hl,hord⟩
  · left
    have ht : Level (dir 51 13) P 36 := by
      intro d hd
      have := hl d hd
      rw [wt_dir,dir_one] at this
      rw [wt_dir,dir_one]
      omega
    refine ⟨hl,fun d hd => ?_⟩
    have hh := h.guide (by decide) (by decide) ht d hd
    have hx := hq d hd
    rw [wt_axis] at hx
    rw [wt_dir,dir_one] at hh ⊢
    omega
  · right
    let a := 4-s
    have ha : 0 < a := by dsimp [a]; omega
    have hs' : s+a = 4 := by dsimp [a]; omega
    have ht : Top (dir s 1) P 36 :=
      top_of_mem (by simpa [Level] using hl) h.outer.2.vertex (by simp [wt_idx])
    obtain ⟨p,hp',hh⟩ := Arc.regular h.tall h.layerQ (n := 19) h.equation h.jn
      (by decide) ht (by omega) hord (by decide) ha (by omega) (by intro j; omega)
    have hl' := h.guide (by simp) (by simp; omega) hl
    refine ⟨s,a,p,hs,ha,hs',hp'.trans_ne hz,hl,hl',hh,?_⟩
    exact h.partner (k := 3) hs ha hl hl' (by rw [hp']; exact hord) (by decide)
      (by omega) hh

theorem cases (hγ : 0 < γ) :
    ∃ U V T : Plane K, Data γ U V T f J ∧ (Regular U V ∨ QuadraticPair U 36 9) := by
  obtain ⟨U,V,T,g,hU⟩ := h.lower hγ
  obtain ⟨c,hc,ht⟩ := (g.witness hγ).four_tilt rfl hU
  have h' := g.shear (by decide : 0 < 1) hγ c
  refine ⟨_,_,_,h',?_⟩
  apply Or.imp_left (h'.regular hγ hc)
  exact ht.elim (fun hm => (h'.witness hγ).four_cap rfl hc hm) Or.inl

end Data
end J2.Eleven
