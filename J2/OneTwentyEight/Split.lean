module

public import J2.Poles.Forced
public import J2.Local.GridTree
public import J2.HundredEight.FourTerminal

/-! # The sixfold column in degree 128 splits into two triple columns -/

@[expose] public section
noncomputable section
namespace J2.OneTwentyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q R : Plane K} {f : Polynomial K} {J z : K} {a b d e l : ℕ}

theorem slope (h : ChildStep 3 4 8 3 6 a b d e l)
    (ht : Sieve.survives 3 4 6 d e l = true) :
    a = 1 ∧ b = 2 ∧ d = 10 ∧ e = 5 ∧ (l = 3 ∨ l = 4) := by
  have check : Sieve.children 3 4 8 3 6
      (fun d e l => Sieve.survives 3 4 6 d e l && decide (¬(d = 10 ∧ e = 5 ∧ (l = 3 ∨ l = 4)))) = false := by
    decide +kernel
  have he : d = 10 ∧ e = 5 ∧ (l = 3 ∨ l = 4) := by
    by_contra hn
    exact Bool.noConfusion (check.symm.trans (h.accept (by simp [ht,hn])))
  have := h.weight
  have := h.source
  omega

theorem child (h : Chart P Q 3 4 8 3 6) :
    ∃ U V, Shifts 3 4 3 6 P Q U V ∧ Chart U V 3 4 8 3 6 ∧ Tie U V 3 4 6 1 2 ∧
      ∃ w : K, w ≠ 0 ∧ Chart (centerFace (inward 1 2) (-18) 1 w U)
        (centerFace (inward 1 2) (-24) 1 w V) 3 4 10 5 3 := by
  obtain ⟨U,V,a,b,d,e,path,h',t,u,he|⟨he,H,hH,hm⟩⟩ := h.resolve
  · have ht := u.terminal he (h'.critical t u he) h'.bound (by decide)
    exact absurd ht (by decide)
  obtain ⟨w,l,v,hw,hc⟩ := h'.descend t u he hH hm
  obtain ⟨rfl,rfl,rfl,rfl,hl⟩ := slope v (hc.survives v.smaller.le)
  rcases hl with rfl|rfl
  case inr =>
    have hw₀ : w = 0 := by
      by_contra hn
      have hh := ((hH.column_gaps t.coprime).order_bound hn).trans_eq (hH.degree t.bp)
      rw [hw] at hh
      omega
    subst w
    have ht := hc.gridTree ((grid_one U).zero_child t.first)
      ((grid_one V).zero_child t.second) le_rfl
    exact absurd ht (by decide +kernel)
  refine ⟨U,V,path,h',t,w,?_,hc⟩
  rintro rfl
  rw [row_order_zero] at hw
  have hh := hH.column_class t.coprime
    (coeff_natTrailingDegree_ne_zero.mpr (hH.col_ne t.bp))
  rw [hw] at hh
  exact absurd hh (by decide)

abbrev Input (P Q R : Plane K) (f : Polynomial K) (J : K) := Data 3 4 8 3 8 5 P Q R f J

theorem focus (h : Input P Q R f J) (hz : f.rootMultiplicity z = 6) :
    Vanishes (center z P) (center z Q) 18 64 10 := by
  have hv := h.vanish (E := 96) (F := 128) (i := 10) (u := 35)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,_,V,v,_,_,_,_,hw,_,hs,he⟩ :=
    (h.table.forward 64).at_root h.first h.monic h.degree hz (by decide) (by decide)
      (by decide) (by decide : 10 < 64)
  have hn : entry V 10 (3*(8-6)-1) = (0:K) := by
    by_contra hh
    exact absurd (hw.global_weight (by decide) (by decide) hh h.source (by decide)) (by decide)
  rw [hv,hn,add_zero] at he
  rw [← he] at hs
  exact hs

end J2.OneTwentyEight
