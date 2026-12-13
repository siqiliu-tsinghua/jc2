module

public import J2.Sixfold.Bounds
public import J2.Cluster.Unique
public import J2.Cover.Full
public import J2.Cover.Orbit

/-! # A sixfold column with two distinct terminal directions at (128,224) -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Fourth
open MvPolynomial Residue Cover Sixfold Cluster

open scoped Classical

variable {K : Type*} [Field K] {P Q : Plane K} {e : ℕ} {a b c d t w l J : K}

def jet (a b c d : K) := C a+C b*x K+C c*x K^2+C d*x K^3

def Reg (P : Plane K) (e : ℕ) (a b c d : K) :=
  Bound (inward 4 1) (subst (x K) (y K+jet a b c d) P) (-(↑(e*8:ℕ):ℤ))

theorem regular (h : Bound (mixed 4 1) P (↑(e*8:ℕ))) (v : K) :
    Reg (C v*reindex (mixed 4 1) (↑(e*8:ℕ)) 1 P) e 0 0 0 0 := by
  simpa [Reg,jet] using Cover.original_bound h v

theorem Reg.shift {n : ℕ} (h : Reg P e 0 0 c d) (hn : 2 ≤ n) (z : K) :
    Reg (subst (x K) (shiftY n z) P) e 0 0
      (if n = 2 then c-z else c) (if n = 3 then d-z else d) := by
  unfold Reg at *
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl|rfl|hh
  · convert h using 1
    simp only [jet,shiftY,subst_subst,map_add,map_sub,map_mul,map_pow,subst_x,subst_y,subst_C,
      ite_true,ite_false,show (2:ℕ) ≠ 3 by decide]
    congr 2
    ring
  · convert h using 1
    simp only [jet,shiftY,subst_subst,map_add,map_sub,map_mul,map_pow,subst_x,subst_y,subst_C,
      ite_true,ite_false,show (3:ℕ) ≠ 2 by decide]
    congr 2
    ring
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  convert h.subst (bound_x _ _) (bound_shiftY (by simp; omega) z (n := n)) using 1
  simp only [jet,shiftY,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,subst_C]
  congr 2
  ring

def slide (a t : K) (P : Plane K) := subst (x K) (shiftY 1 t) (center a P)

def simple (w l : K) (e : ℕ) (P : Plane K) :=
  subst (x K) (shiftY 1 l) (child 5 4 e w P)

structure Face (P : Plane K) (e : ℕ) (w l : K) : Prop where
  hill : Bound (inward 5 4) P (-(↑(30*e:ℕ):ℤ))
  low : Bound (inward 10 7) P (-(↑(55*e:ℕ):ℤ))
  high : Bound (inward 3 2) (simple w l e P) (-(↑(3*e:ℕ):ℤ))

theorem face (h : Bound (inward (↑(5:ℕ)) (↑(4:ℕ))) P (-((↑(5:ℕ):ℤ)*(e*6:ℕ))))
    (hs : Bound (inward (↑(5:ℕ)) (↑(7:ℕ))) (child 5 4 e 0 P) (-((↑(5:ℕ):ℤ)*(e*2:ℕ))))
    (ht : Bound (inward (↑(3:ℕ)) (↑(2:ℕ))) (simple w l e P) (-((↑(3:ℕ):ℤ)*(e*1:ℕ)))) :
    Face P e w l := by
  have he : zoom 5 4 P = x K^(5*(e*6))*child 5 4 e 0 P := by
    rw [← Nat.cast_mul] at h
    rw [zoom_eq h]
    simp [child,centerFace]
  have hb := combine he hs (by decide) (by decide)
  refine ⟨by convert h using 1; omega,?_,by convert ht using 1; omega⟩
  intro m hm
  have hh := hb _ hm
  rw [wt_inward] at hh ⊢
  omega

variable [CharZero K] [IsAlgClosed K]

theorem profile (h : Chart P Q 4 7 8 3 6) (hn : Parent P 4 8 2) :
    ∃ t w l : K, w ≠ 0 ∧ Face (subst (x K) (shiftY 1 t) P) 4 w l ∧
      Face (subst (x K) (shiftY 1 t) Q) 7 w l := by
  obtain ⟨U,V,i,j,d,e,path,h',t,u,he|⟨hlt,H,hH,hm⟩⟩ := h.resolve
  · exact absurd (h'.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hc⟩ := Cluster.split h' (transfer hn path.border_eq.1)
    (grid_one _) (grid_one _) t u hlt hH hm
  have eq : live 4 7 8 3 2 0 1 6 = [⟨5,4,2,7,2,[1]⟩] := by decide +kernel
  simp only [eq,List.mem_singleton,Choice.mk.injEq] at hc
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hc
  obtain ⟨w,hw,hz⟩ := Cluster.realize (hH.col_ne t.bp) ho (show 1 ∈ Opposite.masses L by simp [hl])
  have hg := h'.child t u hH 0 h₀ (by decide)
  have hf := h'.child t u hH w hz (by decide)
  obtain ⟨z,rfl,rfl⟩ := Sixfold.linear path t (by decide)
  obtain ⟨_,_,p,_,v⟩ := hg.forced (by decide +kernel) (by decide : Nat.Coprime 5 7) (by decide)
  obtain ⟨rfl,rfl⟩ := same p v (by decide)
  obtain ⟨_,_,q,_,v'⟩ := hf.forced (by decide +kernel) (by decide : Nat.Coprime 3 2) (by decide)
  obtain ⟨l,rfl,rfl⟩ := Sixfold.linear q v' (by decide)
  exact ⟨z,w,l,hw,face t.first v.first v'.first,face t.second v.second v'.second⟩

structure Side (P : Plane K) (e : ℕ) (a b c d w l : K) : Prop extends Face P e w l where
  reg : Reg P e a b c d
  deg : Bound ordinary P (↑(e*8:ℕ))
  root : Starts P (e*6)

omit [CharZero K] [IsAlgClosed K] in
theorem side (h : Reg P e 0 0 c d) (hb : Bound ordinary P (↑(e*8:ℕ)))
    (hr : Starts (center a P) (e*6)) (hf : Face (slide a t P) e w l) :
    Side (slide a t P) e (-a) (-t) c d w l := by
  refine ⟨hf,?_,(hb.subst (bound_x _ _) (bound_center (by decide) a)).subst
    (bound_x _ _) (bound_shiftY (by decide) t),hr.shift (by simp [shiftY])⟩
  unfold Reg at *
  convert h using 1
  simp only [slide,jet,center,shiftY,subst_subst,map_add,map_mul,map_pow,map_neg,map_zero,
    subst_x,subst_y,subst_C]
  congr 2
  ring

structure Input (P Q : Plane K) (a b c d w l J : K) : Prop where
  left : Side P 4 a b c d w l
  right : Side Q 7 a b c d w l
  an : a ≠ 0
  wn : w ≠ 0
  jn : J ≠ 0
  eqn : localJac 32 56 P Q = C J*x K^85

theorem input {H : Plane K} {z : K} (h : Branch P Q H z 32 4 7 24 8 4 1 8 3 6) :
    ∃ (U V : Plane K) (a b c d w l J : K), Input U V a b c d w l J := by
  obtain ⟨U,V,J,g,c,d,h₁,h₂⟩ := Cover.input_keep h (by decide) rfl (by decide) (by decide)
    (by norm_num; intros; omega) (R := fun F G => ∃ p q, Reg F 4 0 0 p q ∧ Reg G 7 0 0 p q)
    (fun b d => ⟨0,0,regular h.leading_left.bound b,regular h.leading_right.bound d⟩)
    (by
      rintro F G n w hn ⟨c,d,hF,hG⟩ _
      exact ⟨_,_,hF.shift hn w,hG.shift hn w⟩)
  obtain ⟨a,ha,ho,_⟩ := Cover.orbit h
  have hh := g.chart (ho a rfl) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hp := Cover.positive_zero h
  have hj : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 ∨
      (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by omega
  have hd : (GD.unitLeading (col H)).rootMultiplicity 0 ∣ 2 := by rcases hj with h|h <;> simp [h]
  obtain ⟨t,w,l,hw,h₃,h₄⟩ := profile hh
    (parent_of_order (by decide) g.monic.ne_zero g.axis.first hd a)
  refine ⟨_,_,_,_,c,d,w,l,J,side h₁ g.first hh.first h₃,side h₂ g.second hh.second h₄,
    neg_ne_zero.mpr ha,hw,g.axis.jn,?_⟩
  have hj : localJac 32 56 U V = C J*x K^85 := g.axis.equation
  simp only [slide,center,localJac_subst_y,hj,map_mul,map_pow,subst_x,subst_C]
  simp [shiftY,y,x]

end J2.TwoTwentyFour.Fourth
