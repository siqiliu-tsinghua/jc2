module

public import J2.Broad.Child

/-! # The only early slope would force a simple centre of odd source order -/

@[expose] public section
noncomputable section
namespace J2.Broad
open Polynomial Residue CommonRow Cluster

variable {K : Type*} [Field K] {P Q U V T W H : Plane K}
    {f g p q : K[X]} {z J u L v c : K} {i j k d e n a b m : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

variable [CharZero K] [IsAlgClosed K]

theorem centre_simple {p q : K} (hf : f ≠ 0) (hz : f.rootMultiplicity z = 1)
    (hp : p ≠ 0) (hq : q ≠ 0) (hP : border P = C p*f^2) (hQ : border Q = C q*f^3)
    (hn : J ≠ 0) (hj : First (localJac 30 45 P Q) 55 (C J)) : False := by
  obtain ⟨W,hw,hW⟩ := hj.eq
  have hs : UnitSource 30 45 55 (center z P) (center z Q) := by
    refine ⟨center z W,?_,?_⟩
    · rw [center,localJac_subst_y,hw,map_mul,map_pow,subst_x,
        show MvPolynomial.pderiv 1 (y K+MvPolynomial.C z) = 1 by simp [y],mul_one]
    rw [border_center,hW,eval_comp,eval_C]
    exact hn
  have hl : border P ≠ 0 := by
    rw [hP]; exact mul_ne_zero (C_ne_zero.mpr hp) (pow_ne_zero _ hf)
  have hr : border Q ≠ 0 := by
    rw [hQ]; exact mul_ne_zero (C_ne_zero.mpr hq) (pow_ne_zero _ hf)
  apply UnitSource.simple (D := 15) hs (row_center_starts hl ?_) (row_center_starts hr ?_)
    (by decide) (by decide) (by decide) (by decide)
  · rw [hP,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hp) (pow_ne_zero _ hf)),
      rootMultiplicity_C,order_pow hf,hz]
  rw [hQ,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hq) (pow_ne_zero _ hf)),
    rootMultiplicity_C,order_pow hf,hz]

theorem Triple.early (hc : Triple P Q) (t : Tie P Q 2 3 3 a b)
    (u : Cut 2 3 6 7 3 a b d e) (w : Split P Q H 2 3 3 a b)
    (hm : ∀ z : K, (col H).rootMultiplicity z ≠ 3) (ha : a*4 ≤ b*3) : False := by
  have hd := UnitSource.degree_dvd (D := 6) (c := 7) (k := 3) (r := 2) (s := 3)
    (by decide) (by decide) (by decide) hc.source t u w hm
  have hb := w.width t.ap t.bp t.coprime
  have := t.ap
  have := t.bp
  have := u.source
  have := u.weight
  rcases (show (a = 1 ∧ b = 3 ∧ d = 15 ∧ e = 20) ∨
      (d = 9 ∧ e = 13) ∨ (d = 12 ∧ e = 19) by omega) with
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨J,hJ,hj⟩ := UnitSource.next (D := 6) (c := 7) (r := 2) (s := 3)
      hc.source (by decide) t u
    obtain ⟨hf,he,⟨p,hp,hP⟩,⟨q,hq,hQ⟩⟩ := w.normalized t
    obtain ⟨z,hz⟩ := simple_root hf.ne_zero he
      (fun z => by rw [GD.unit_order (w.col_ne t.bp)]; exact hm z)
    exact centre_simple hf.ne_zero hz hp hq hP hQ hJ hj
  · exact absurd hd (by decide)
  exact absurd hd (by decide)

theorem exclude {s : TwoRoots.Coords K} (h : Eighteen.Wide P Q s J) : False := by
  obtain ⟨U,V,F,i,f,hs,hp,hq,he,hi,hl⟩ := triple h
  obtain ⟨A,B,H,a,b,d,e,path,hc,t,u,_,w,hm⟩ := (Triple.resolve ⟨hp,hq,hs⟩)
  exact hc.early t u w hm (hc.slope t u w hm he (he.shifts hi path) hl)

end J2.Broad
