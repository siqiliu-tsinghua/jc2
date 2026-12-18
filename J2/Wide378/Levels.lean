module

public import J2.Wide378.Diagonal
public import J2.Seventeen.Outside.Sample

/-! # The diagonal split and the slope two thirds -/

@[expose] public section
noncomputable section
namespace J2.Wide378
open Polynomial Poles Residue
open scoped Classical

open Seventeen (Frame edge reduce_level)

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G S T : Plane K} {f : K[X]} {z t a b J v : K}
    {i j k l N : ℕ}

namespace Column
variable (h : Column k P Q f J)
include h

theorem frame {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hl : b < 2*a) (hp : Level (dir b a) P 72) : Frame 36 P a b 18 := by
  obtain ⟨_,ho⟩ := h.tall.outer (layer_border h.second (h.monic.pow 3).ne_zero 54)
    h.jn (by decide : ((88:ℕ):ℤ) = 36+54-2) h.equation
  have hx : 0 < dir b a 0 := by simpa
  have hy : 0 < dir b a 1 := by simpa
  have ht : Top (dir b a) P ((↑(72:ℕ))*(a:ℤ)) := top_of_mem hp h.vertex (by simp [wt_idx])
  refine ⟨ha,hb,hc,hp,ht.faceCol_ne hx.ne',hp.faceCol_degree h.vertex hx hy,?_⟩
  intro z
  have hh := (ho hy hx.ne' (by rw [dir_zero]; omega : dir b a 0*36 < (↑(72:ℕ))*(a:ℤ)) ht z).2
  unfold edge
  rw [show 2*36 = 72 by rfl]
  omega

theorem fourth (hp : Level (dir 4 3) P 72)
    (hn : (edge 36 P 3 4).rootMultiplicity 0 ≠ 72) : False := by
  have r := h.frame (a := 3) (b := 4) (by decide) (by decide) (by decide) (by decide) hp
  have hm := r.mass (lt_of_le_of_ne ((order_le_degree _ _).trans_eq r.degree) hn)
  have hs (z : K) : (edge 36 P 3 4).rootMultiplicity z ≤ 18 := by
    by_cases hz : z = 0
    · subst z; omega
    have := r.orbit hz
    omega
  have hne : ¬∃ z, PureRow (dir 4 3) P 72 z := by
    rintro ⟨z,c,hc,he⟩
    have := hs z
    change edge 36 P 3 4 = _ at he
    rw [he,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc)
      (pow_ne_zero _ (X_sub_C_ne_zero _))),rootMultiplicity_C,zero_add,
      rootMultiplicity_X_sub_C_pow] at this
    omega
  obtain ⟨_,z,hz,hd⟩ := outer_pole (E := 36) (F := 54) (c := 2) h.equation h.jn
    (by decide) h.vertex (by decide) (by decide) (by decide) (by decide) (by decide) hp hne
  change 0 < (edge 36 P 3 4).rootMultiplicity z at hz
  change (72:ℤ) ∣ 5*↑((edge 36 P 3 4).rootMultiplicity z) at hd
  have := hs z
  have := r.step z
  omega

theorem thirds (hp : Level (dir 1 1) P 72) (hf : MonoRow (dir 1 1) P 72) :
    Level (dir 3 2) P 72 := by
  by_contra hb
  have hh := (hf.top (dir 3 2)).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at hh
  obtain ⟨u,t,hu,ht,hb',d,hd,hlt⟩ := hp.next hh hb
  let y := blend (dir 1 1) (dir 3 2) u t
  have hx : 0 < y 0 := by simp [y,blend]; nlinarith
  have hy : 0 < y 1 := by simp [y,blend]; omega
  have he : y 1 < y 0 := by simp [y,blend]; nlinarith
  have he' : 2*y 0 < 3*y 1 := by simp [y,blend]; omega
  rw [show u*(↑(2*36:ℕ)*dir 1 1 1)+t*(↑(2*36:ℕ)*dir 3 2 1) =
    ↑(2*36:ℕ)*y 1 by simp [y,blend]; ring] at hb' hd
  have hn : (faceCol y (↑(2*36:ℕ)*y 1) P).rootMultiplicity 0 ≠ (2*36) := by
    intro hz
    have hm := zero_mono hb' h.vertex hx hy hz
    rw [hm.eq hd,wt_idx,Nat.cast_zero,zero_mul,zero_add] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨a,b,c,ha,hb,hc,hco,h₁,h₂,hl,hf⟩ := reduce_level hx hy hb'
  rw [hf] at hn
  rw [h₁,h₂] at he he'
  have hab : a < b := by exact_mod_cast lt_of_mul_lt_mul_left he hc.le
  have hw : 2*b < 3*a := by
    rw [mul_left_comm 2,mul_left_comm 3] at he'
    exact_mod_cast lt_of_mul_lt_mul_left he' hc.le
  have r := h.frame ha hb hco (by omega) hl
  have ht := r.mass (lt_of_le_of_ne ((order_le_degree _ _).trans_eq r.degree) hn)
  obtain ⟨rfl,rfl⟩ : a = 3 ∧ b = 4 := by omega
  exact h.fourth hl hn

theorem levels (hp : Level (dir 1 1) P 72) :
    ∃ U V, Column k U V f J ∧ Level (dir 1 1) U 72 ∧
    (Level (dir 3 2) U 72 ∨ (faceCol (dir 1 1) ↑(72:ℕ) U).rootMultiplicity 0 = 36) := by
  have hh (a : K) : Column k (subst (x K) (shiftY 1 a) P)
      (subst (x K) (shiftY 1 a) Q) f J :=
    ⟨h.toFace.shear a (by decide),h.mark,h.kp,h.ku,h.light⟩
  by_cases hs : ∃ z, PureRow (dir 1 1) P 72 z
  · obtain ⟨z,hz⟩ := hs
    obtain ⟨hl,hm⟩ := hz.translate hp (by decide) (n := 1) rfl
    exact ⟨_,_,hh z,hl,Or.inl ((hh z).thirds hl hm)⟩
  obtain ⟨_,z,hz,hd⟩ := outer_pole (E := 36) (F := 54) (c := 2) h.equation h.jn
    (by decide) h.vertex (by decide) (by decide) (by decide) (by decide) (by decide) hp hs
  have hn := (top_of_mem hp h.vertex (by simp [wt_idx])).faceCol_ne (by decide)
  have he := hp.faceCol_degree h.vertex (by decide) (by decide)
  have hu := lt_of_le_of_ne ((order_le_degree _ z).trans_eq he)
    (fun h => hs ⟨z,full_multiplicity hn he h⟩)
  simp only [dir_zero,dir_one,one_mul,mul_one] at hd hz hu
  change (36:ℤ) ∣ 1*↑((faceCol (dir 1 1) ↑(72:ℕ) P).rootMultiplicity z) at hd
  have hz' : (faceCol (dir 1 1) ↑(72:ℕ) P).rootMultiplicity z = 36 := by omega
  refine ⟨_,_,hh z,hp.subst (bound_x K _) (bound_shiftY (n := 1) (by decide) z),Or.inr ?_⟩
  rw [OuterOrders.diagonal_shift hp z (by rw [zero_add,hz']; decide),zero_add,hz']

end Column

end J2.Wide378
