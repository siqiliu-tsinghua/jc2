module

public import J2.TwoHundred.Split
public import J2.Poles.EndForm
public import J2.Poles.Face
public import J2.Sixfold.Shift
public import J2.Cover.Single

/-! # The two conjugate quintuple centers of the (126,210) column -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open Polynomial Residue Poles Cluster Opposite GD

variable {K : Type*} [Field K] {P Q H R : Plane K} {z b J : K}
  {f : Polynomial K}

abbrev Input (P Q R : Plane K) (z J : K) :=
  Data 3 5 6 2 12 4 P Q R (X^10*(X+C z)^2) J

abbrev left (P : Plane K) := focus 1 2 (3*10) P
abbrev right (Q : Plane K) := focus 1 2 (5*10) Q
def pair (z b : K) : Polynomial K := C (z^2)*((X-C b)*(X+C b))^5

structure Stage (P Q : Plane K) (z b : K) : Prop where
  nz : b ≠ 0
  tie : Tie P Q 3 5 10 1 2
  first : border (left P) = (pair z b)^3
  second : border (right Q) = (pair z b)^5
  child : ∀ a : K, a = b ∨ a = -b →
    Chart (center a (left P)) (center a (right Q)) 3 5 2 3 5
  term : ∀ a : K, a = b ∨ a = -b →
    Tie (center a (left P)) (center a (right Q)) 3 5 5 1 3

theorem factor [CharZero K] (hf : f.Monic) (hd : f.natDegree = 10) (hb : b ≠ 0)
    (h₁ : f.rootMultiplicity b = 5) (h₂ : f.rootMultiplicity (-b) = 5) :
    f = ((X-C b)*(X+C b))^5 := by
  have hc : IsCoprime (X-C b) (X-C (-b)) :=
    coprime_linear (by
      simp only [eval_sub,eval_X,eval_C]
      intro e
      exact hb (by linear_combination e/2))
  have h := pow_rootMultiplicity_dvd f b
  have h' := pow_rootMultiplicity_dvd f (-b)
  rw [h₁] at h
  rw [h₂] at h'
  rw [mul_pow,← sub_neg_eq_add,← map_neg]
  have hm := (monic_X_sub_C b).pow 5
  have hn := (monic_X_sub_C (-b)).pow 5
  exact eq_of_monic_of_dvd_of_natDegree_le (hm.mul hn) hf
    (hc.pow.mul_dvd h h') (by rw [hd,natDegree_mul hm.ne_zero hn.ne_zero]; simp)

theorem front_pair {r : ℕ} (hp : Bound (inward 1 2) P (-↑(r*10:ℕ)))
    (hs : border P = (X^10*(X+C z)^2)^r)
    (hu : ∃ c : K, c ≠ 0 ∧ border (focus 1 2 (r*10) P) =
      C c*(((X-C b)*(X+C b))^5)^r) :
    border (focus 1 2 (r*10) P) = (pair z b)^r := by
  obtain ⟨c,_,he⟩ := hu
  have hm := (((monic_X_sub_C b).mul (monic_X_add_C b)).pow 5).pow r
  have hd : ((((X-C b)*(X+C b))^5)^r).natDegree = r*10 := by
    rw [natDegree_pow,natDegree_pow,natDegree_mul (monic_X_sub_C b).ne_zero
      (monic_X_add_C b).ne_zero,natDegree_X_sub_C,natDegree_X_add_C]
  have hp' : Bound (inward (↑(1:ℕ)) (↑(2:ℕ))) P (-((↑(1:ℕ):ℤ)*↑(r*10:ℕ))) := by simpa
  have ht := hp'.initial_top (by decide)
  change (border (focus 1 2 (r*10) P)).coeff (r*10) = _ at ht
  have hx := coeff_X_pow_mul (((X+C z)^2)^r) (r*10) 0
  rw [zero_add] at hx
  rw [he,coeff_C_mul,← hd,hm.coeff_natDegree,hd,mul_one,hs,mul_pow,← pow_mul,
    mul_comm 10,hx,coeff_zero_eq_eval_zero,eval_pow,eval_pow,eval_add,eval_X,eval_C,zero_add] at ht
  rw [he,pair,ht]
  simp only [mul_pow,map_pow]

variable [CharZero K] [IsAlgClosed K]

theorem input (h : Branch P Q H z 42 3 5 30 12 3 1 6 2 10) :
    ∃ (U V W : Plane K) (a J : K), a ≠ 0 ∧ Input U V W a J := by
  obtain ⟨L,κ,ho,hz,hm⟩ := h.support
  rw [show (Sieve.Edge.mk 30 12 3 1 6 2 10).positive 3 5 = [(0,[10])] by decide +kernel,
    List.mem_singleton,Prod.mk.injEq] at hm
  have hd : L.natDegree = 10 := by rw [← Opposite.masses_total,hm.2]; rfl
  obtain ⟨U,V,W,F,J,g,hw,h₀,_⟩ := input_column h (γ := 4) rfl rfl
  rw [h.column_mass ho,hd] at h₀
  have hn := pow_ne_zero 3 h.root_ne
  have he := two_roots (a := 2) (b := 10) g.monic hn g.degree h₀ hw
  have ht := g.translate (z^3)
  rw [he,mul_comp,pow_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm] at ht
  exact ⟨_,_,_,_,_,hn,ht⟩

theorem resolve (g : Chart P Q 3 5 6 2 10) :
    ∃ H b, Tie P Q 3 5 10 1 2 ∧ Cut 3 5 6 2 10 1 2 2 3 ∧
      Split P Q H 3 5 10 1 2 ∧ b ≠ 0 ∧ (col H).rootMultiplicity b = 5 ∧
        (col H).rootMultiplicity (-b) = 5 := by
  obtain ⟨U,V,a,b,d,e,path,h,t,u,he|⟨hlt,H,s,hm⟩⟩ := g.resolve
  · exact absurd (h.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  have hn : Parent U 3 6 6 := fun _ _ h _ => h
  obtain ⟨L,ho,hL⟩ := Cluster.split h hn (grid_one _) (grid_one _) t u hlt s hm
  have eq : live 3 5 6 2 6 0 1 10 = [⟨1,2,2,3,0,[5]⟩] := by decide +kernel
  rw [eq,List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,_,hl⟩ := hL
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  obtain ⟨x,hx,hx'⟩ := Cluster.realize (s.col_ne t.bp) ho (show 5 ∈ masses L by simp [hl])
  refine ⟨H,x,t,u,s,hx,hx',?_⟩
  rw [← unit_order (s.col_ne t.bp),ho.order (neg_ne_zero.mpr hx),neg_sq,← ho.order hx,
    unit_order (s.col_ne t.bp),hx']

theorem stage_face (g : Face 3 5 6 2 12 P Q (X^10*(X+C z)^2) J) (hz : z ≠ 0) :
    ∃ b, Stage P Q z b := by
  have h₀ : (X^10*(X+C z)^2).rootMultiplicity 0 = 10 := by
    rw [rootMultiplicity_mul g.monic.ne_zero,order_pow X_ne_zero,row_order_zero,
      natTrailingDegree_X,mul_one,rootMultiplicity_eq_zero (by simp [IsRoot,hz]),add_zero]
  have h := g.at_zero h₀ (by decide)
  obtain ⟨H,b,t,u,s,hb,h₁,h₂⟩ := resolve h
  have hn := s.col_ne t.bp
  obtain ⟨α,β,hα,hβ,hp,hq⟩ := s.powers
  have hf := factor (unit_monic hn) ((unit_degree hn).trans (s.degree t.bp)) hb
    ((unit_order hn _).trans h₁) ((unit_order hn _).trans h₂)
  have hh (a : K) (ha : a = b ∨ a = -b) :
      Chart (center a (left P)) (center a (right Q)) 3 5 2 3 5 :=
    h.child t u s a (by rcases ha with rfl|rfl <;> assumption) (by decide)
  refine ⟨b,hb,t,front_pair (by simpa using t.first) g.first ?_,
    front_pair (by simpa using t.second) g.second ?_,hh,?_⟩
  · rw [← hf]
    apply TwoHundred.scalar_lead hn hα
    rw [focus,t.first.border_reindex]
    change col (front P (3*10) 1 2) = _
    rw [hp,map_mul,col_C,map_pow]
  · rw [← hf]
    apply TwoHundred.scalar_lead hn hβ
    rw [focus,t.second.border_reindex]
    change col (front Q (5*10) 1 2) = _
    rw [hq,map_mul,col_C,map_pow]
  · intro a ha
    obtain ⟨U,V,path,_,t'⟩ := (hh a ha).forced (a := 1) (b := 3) (by decide +kernel)
      (by decide) rfl
    obtain ⟨rfl,rfl⟩ := Sixfold.same path t' (by decide)
    exact t'

theorem stage (g : Input P Q R z J) (hz : z ≠ 0) : ∃ b, Stage P Q z b :=
  stage_face g.toFace hz

end J2.TwoTen.Ten
