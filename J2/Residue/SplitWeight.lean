module

public import J2.Residue.AfterWeight
public import J2.Residue.Two
public import J2.Residue.LinearWeight
public import J2.OneFifty.Endgame

/-! # Cubic and quartic tests on the two-to-one diagonal split -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

variable {K : Type*} [Field K] {P Q B R : Plane K} {E F q j N : ℕ} {b c : K} {t : ℤ}

def splitWeight (j : ℕ) (b c : K) : Plane K := y K^j*(y K-C b*x K-C c)

def backWeight (j : ℕ) (b c : K) : Plane K := y K^j*(y K-C b-C c*x K)

theorem split_level (j : ℕ) (b c : K) : Level (dir 1 1) (splitWeight j b c) (j+1) := by
  unfold Level
  rw [Nat.cast_add,add_mul,Nat.cast_one,one_mul]
  exact ((bound_y K _).pow _).mul (((bound_y K _).sub
    ((bound_x K _).C_mul _)).sub ((bound_C _ _).mono (by decide)))

theorem split_invert (j : ℕ) (b c : K) :
    invert 1 (j+1) (splitWeight j b c) = backWeight j b c := by
  have hy := bound_y K (dir 1 1)
  have hx := bound_x K (dir 1 1)
  have hc : Bound (dir 1 1) (C c) 1 := (bound_C _ _).mono (by decide)
  have hh := (hy.sub (hx.C_mul b)).sub hc
  have he : reindex (dir 1 1) 1 1 (y K) = y K := by simpa using reindex_ypow K (dir 1 1) 1
  have hu : reindex (dir 1 1) 1 1 (x K) = 1 := reindex_x K (dir 1 1)
  unfold invert splitWeight backWeight
  rw [Nat.cast_one,Nat.cast_add,add_mul,Nat.cast_one,one_mul,
    show (j:ℤ)*1+1 = j*dir 1 1 1+dir 1 1 1 by rfl,
    (hy.pow j).reindex_mul hh,reindex_ypow,map_sub,map_sub,reindex_C_mul,reindex_C]
  simp [he,hu]

theorem at_large (j : ℕ) (b c : K) :
    zoom 1 1 (center 0 (backWeight j b c)) =
      x K^j*(y K^j*(x K*y K-C b-C c*x K)) := by
  simp only [zoom,center,backWeight,map_mul,map_sub,map_pow,map_zero,subst_y,subst_x,
    subst_C,pow_one,add_zero,mul_pow]
  ring

theorem at_small (j : ℕ) (b c : K) :
    zoom 1 1 (center b (backWeight j b c)) =
      x K^1*((x K*y K+C b)^j*(y K-C c)) := by
  simp only [zoom,center,backWeight,map_mul,map_sub,map_pow,map_add,subst_y,subst_x,subst_C,
    pow_one,add_sub_cancel_right]
  ring

theorem kill_split [CharZero K] [IsAlgClosed K] (h : Piece P (backWeight j b c*Q) B R (3*E) N)
    (hs : Source P Q (2*E) (2*F) t) (hc : t ≤ 0)
    (he : 0 < E) (hq : E+q = F) (hl : 2 ≤ j) (hu : j ≤ 3)
    (hn : 4*E+2*F+20 ≤ N) (hd : (border P).natDegree = 3*E)
    (hb : b ≠ 0) (h₀ : (border P).rootMultiplicity 0 = 2*E)
    (h₁ : (border P).rootMultiplicity b = E)
    (hp : Bound (inward 1 1) (center 0 P) (-(↑(2*E:ℕ):ℤ)))
    (hp' : Bound (inward 1 1) (center b P) (-(E:ℤ)))
    (ha : ∀ z : K, (initialCol (center b P) 1 1 E).natDegree = E → 0 < E →
      (initialCol (center b P) 1 1 E).rootMultiplicity z = E → z = c) :
    entry R (2*q+j) (3*E-1) = 0 := by
  by_contra hz
  obtain ⟨z,k,U,V,hk,_,ho,hv,hB,hw⟩ := h.pole (by omega) (by omega) hz
  rw [map_mul] at hv
  by_cases hx : z = 0
  · subst z
    rw [h₀] at ho
    subst k
    exact hw (hv.after_weight hk hB (hs.centered 0) hc le_rfl hp (at_large j b c)
      (j := 2*F-1) (M := 2*E+2*F+10) (by omega) (by omega) (by omega) (.inl (by omega)))
  have hz' : z = b := by
    by_contra h'
    have := three_orders (show border P ≠ 0 by
      intro hh; rw [hh,Polynomial.natDegree_zero] at hd; omega) hx h' hb.symm
    omega
  subst z
  rw [h₁] at ho
  subst k
  apply hw
  apply hv.after_weight hk hB (hs.centered b) hc (by omega) hp' (at_small j b c)
    (j := 2*F-E+j-2) (M := 2*E+2*F+10) (by omega) (by omega) (by omega)
  have hh : (initialCol (center b P) 1 1 E).natDegree = E :=
    (hv.starts hk hB (by omega)).column_degree (by decide) (by decide) (by simpa)
  rw [show 2*E-E = E by omega]
  refine .inr ⟨by omega,fun z => ⟨(order_le_degree _ _).trans_eq hh,fun he' => ?_⟩⟩
  rw [ha z hh he he']
  simp

theorem split_test {c₀ : ℤ} (hc₀ : 1 ≤ c₀) [CharZero K] [IsAlgClosed K] {m n : ℕ} (h : Table P Q R m n 1)
    (hs : Source P Q E F c₀) (hc : c₀ ≤ (E:ℤ)+F) (he : 0 < E)
    (hm : m = 3*E) (hn : n = 3*F) (hq : E+q = F) (hl : 2 ≤ j) (hu : j ≤ 3)
    (hb : b ≠ 0) (h₀ : (faceCol (dir 1 1) m P).rootMultiplicity 0 = 2*E)
    (h₁ : (faceCol (dir 1 1) m P).rootMultiplicity b = E)
    (hp : Bound (inward 1 1) (center 0 (invert 1 m P)) (-(↑(2*E:ℕ):ℤ)))
    (hp' : Bound (inward 1 1) (center b (invert 1 m P)) (-(E:ℤ))) (N : ℕ) :
    ∃ c : K, AtIndex P (splitWeight j b c*Q) m N (q+2) 0 := by
  subst m n
  obtain ⟨c,ha⟩ := align_root (initialCol (center b (invert 1 (3*E) P)) 1 1 E) E
  have hg := split_level j b c
  obtain ⟨S,g⟩ := table h.monic (by omega) (by decide : 0 < 1) h.first
    (n := j+1+3*F) (by rw [Nat.cast_add,add_mul]; exact hg.mul h.second)
  refine ⟨c,_,_,g.forward N,?_⟩
  have hh := g.reverse (4*E+2*F+20)
  have hf : invert 1 (j+1+3*F) (splitWeight j b c*Q) =
      backWeight j b c*invert 1 (3*F) Q := by
    rw [← split_invert]
    unfold invert
    unfold Level at hg
    rw [dir_one] at hg
    rw [Nat.cast_add,add_mul]
    exact hg.reindex_mul h.second 1
  rw [hf] at hh
  have hi := h.source hs (by omega) (E' := 2*E) (F' := 2*F) (by omega) (by omega)
  have hv : idx 0 (3*E) ∈ P.support := mem_support_iff.mpr
    (by rw [← border_coeff,h.monic.border_top]; exact one_ne_zero)
  have hd : (border (invert 1 (3*E) P)) = faceCol (dir 1 1) ↑(3*E:ℕ) P := by
    simpa only [invert,Nat.cast_one,mul_one] using! h.first.border_reindex (1 : Fin 2)
  rw [← g.reverse_entry (u := 2*q+j) (by omega)]
  exact kill_split hh hi (by omega) he hq hl hu le_rfl
    (by
      rw [hd]
      simpa using (show Level (dir 1 1) P (3*E) from h.first).faceCol_degree
        hv (by decide) (by decide)) hb (by rw [hd,h₀]) (by rw [hd,h₁]) hp hp' ha

end J2.Residue
