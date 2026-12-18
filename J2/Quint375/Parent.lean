module

public import J2.Quint375.Child
public import J2.Cluster.Normalized
public import J2.Cluster.Unique
public import J2.Residue.ReadZoom

/-! # The seven simple children cannot supply the selected moment -/

@[expose] public section
noncomputable section
namespace J2.Quint375
open Polynomial Residue Poles
open scoped Classical

open Cluster
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R T U V H : Plane K} {f : Polynomial K} {u J z a : K}

omit [CharZero K] [IsAlgClosed K] in
theorem normalize {a : K} {n : ℕ} {f G : Polynomial K}
    (hp : Bound (inward (↑(6:ℕ)) (↑(7:ℕ))) P (-((↑(6:ℕ):ℤ)*↑(n*12:ℕ))))
    (ha : (border P).coeff (n*12) = u^n)
    (hb : border (focus 6 7 (n*12) P) = Polynomial.C a*f^n)
    (hm : f.Monic) (hd : f.natDegree = 12) (he : f = (Polynomial.X-Polynomial.C 0)^5*G) :
    (border (focus 6 7 (n*12) P)).coeff (n*5) = (u*G.eval 0)^n := by
  have top := (hp.initial_top (by decide)).trans ha
  change (border (focus 6 7 (n*12) P)).coeff (n*12) = _ at top
  have ht : (f^n).natDegree = n*12 := by rw [natDegree_pow,hd]
  rw [hb,Polynomial.coeff_C_mul,← ht,coeff_natDegree,(hm.pow n).leadingCoeff,mul_one] at top
  rw [hb,Polynomial.coeff_C_mul,top,he,map_zero,sub_zero,mul_pow,← pow_mul,mul_comm 5 n]
  have hv := coeff_X_pow_mul (G^n) (n*5) 0
  rw [zero_add,coeff_zero_eq_eval_zero,Polynomial.eval_pow] at hv
  rw [hv,mul_pow]

def outer (z a : K) :=
  (MvPolynomial.C z+y K)*(y K-MvPolynomial.C a*x K)^2

omit [CharZero K] [IsAlgClosed K] in
theorem pushed (t : Tie P Q 4 5 12 6 7)
    (hv : Value P (outer z a*Q) 48 600 20 0) :
    AtIndex (focus 6 7 48 P) (weight z a*focus 6 7 60 Q) 48 480 50 0 := by
  have hc : Carry (center 0 P) (center 0 Q) P Q 0 0 := by
    intro G m n i v _ h
    simpa [center] using h
  have hw : Value (center 0 P) (center 0 (outer z a*Q)) 48 600 20 0 := by
    simpa [center] using hv
  have he : test 6 7 0 0 (zoom 6 7 0) (outer z a) = x K^12*weight z a := by
    simp only [test,weight,outer,map_sub,map_zero,map_mul,map_pow,map_add,subst_y,subst_x,subst_C]
    ring
  obtain ⟨B,R,hr,h₀⟩ := hc.descend hw (by decide) t.ap t.bp t.first
    t.second he (j := 50) (L := 480) rfl (by decide)
  exact ⟨B,R,hr,h₀⟩

theorem twelve (h : Chart P Q 4 5 15 4 12)
    (hn' : Parent P 4 15 3) (ha : (border P).coeff 48 = u^4) (hb : (border Q).coeff 60 = u^5)
    (hz : z ≠ 0) (hv : ∀ a, Value P (outer z a*Q) 48 600 20 0) : False := by
  obtain ⟨H,L,t,c,g,h₀,ho,hl⟩ := unique_split h hn' (by decide)
    (show live 4 5 15 4 3 0 1 12 = [⟨6,7,33,22,5,[1]⟩] by decide +kernel) (by decide)
  have hc : Chart (focus 6 7 48 P) (focus 6 7 60 Q) 4 5 33 22 5 := by
    simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply] using!
      h.child t c g 0 h₀ (by decide)
  have hg : Grid (focus 6 7 48 P) 6 7 (-288) := by
    simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply] using!
      (grid_one P).zero_child t.first
  have hg' : Grid (focus 6 7 60 Q) 6 7 (-360) := by
    simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply] using!
      (grid_one Q).zero_child t.second
  obtain ⟨hf,hd,⟨α,hα,hp⟩,⟨β,_,hq⟩⟩ := g.normalized t
  have hn := (GD.unit_order (g.col_ne t.bp) 0).trans h₀
  obtain ⟨G,hG,_⟩ := order_factor hf.ne_zero 0
  rw [hn] at hG
  refine quint hc hg hg' (normalize (n := 4) t.first ha hp hf hd hG)
    (normalize (n := 5) t.second hb hq hf hd hG) hz ?_
  intro a
  obtain ⟨B,R,hr,he⟩ := pushed t (hv a)
  have he' := hr.border_of_degree (by decide) (hf.pow 4)
    (by rw [natDegree_pow,hd]) hα hp
  have hh := hr.select_power (z := 0) (k := 20) (by rw [he',order_pow hf.ne_zero,hn])
    (by decide) (by decide) (by decide : 50+2*(4*33) < 480)
    ((h.focus_source t c).multiple (weight z a)) (by
      intro x hx hx'
      rw [he',order_pow hf.ne_zero,ho.order hx] at hx' ⊢
      have hm := (Opposite.masses_mem L).mpr
        ⟨_,(GD.root_mem ho.ne).mpr (Nat.pos_of_mul_pos_left hx'),rfl⟩
      simp [hl] at hm
      rw [hm]; decide)
  simpa [center,he] using hh

end J2.Quint375
