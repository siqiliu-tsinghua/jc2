module

public import J2.Five400.Fork
public import J2.DoubleOctuple.Slide

/-! # Weighted residues along the five terminal translations -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]


open DoubleOctuple (Move)

def pull (p : K[X]) := subst (x K) (x K^6*y K + along p)

omit [CharZero K] [IsAlgClosed K] in
theorem compose (z : K) (p : K[X]) (G : Plane K) :
    zoom 5 1 (DoubleOctuple.slide p (zoom 1 1 (center z G))) = pull (C z+X*p) G := by
  simp only [zoom,DoubleOctuple.slide,center,pull,subst_subst,pow_one,subst_x,subst_y,
    subst_C,map_add,map_mul,subst_along,along_C,along_X]
  congr 2
  ring

theorem Site.read_first (h : Site P Q U V z u J w a)
    (hj : j ≤ 12) (hg : j = 12 → (border G).eval z = 0)
    (hv : Value (center z P) (center z (G*Q)) 12 512 (25+j) v) :
    Value (center w (inner 12 z P)) (center w (zoom 1 1 (center z G)*inner 16 z Q))
      9 256 (20+j) v := by
  obtain ⟨k,T,hk,he,hg⟩ : ∃ (k : ℕ) (T : Plane K),
      k ≤ 1 ∧ 20+j-k ≤ 31 ∧ zoom 1 1 (center z G) = x K^k*T := by
    by_cases hn : j = 12
    · obtain ⟨T,hT⟩ := zoom_at_zero (G := center z G) (a := 1) (b := 1) (l := 1)
        (by rw [border_center,eval_comp,eval_add,eval_X,eval_C,zero_add,hg hn]) le_rfl le_rfl
      exact ⟨1,T,by decide,by omega,hT⟩
    exact ⟨0,_,by decide,by omega,by rw [pow_zero,one_mul]⟩
  rw [map_mul] at hv
  have hh : zoom 1 1 (center z Q) = x K^16*inner 16 z Q :=
    zoom_eq (m := 16) h.tie.second
  have ht : AtIndex (inner 12 z P) (T*inner 16 z Q) 12 256 (20+j-k) v :=
    hv.zoom_to (by decide) h.tie.ap h.tie.bp h.tie.first
      (n := k+16) (by rw [map_mul,hg,hh,pow_add]; ring) (by omega) (by omega)
  have hu := (h.toFork.triple he ht).pad 1 k
  rw [map_one,one_mul,one_mul,Nat.sub_add_cancel (by omega)] at hu
  rw [hg,map_mul,map_mul,map_pow,show center w (x K) = x K from subst_x ..,mul_assoc]
  exact hu

theorem Site.read (h : Site P Q U V z u J w a)
    (r : Move (inner 12 z P) (inner 16 z Q) U V w p)
    (hj : j ≤ 12) (hg : j = 12 → (border G).eval z = 0)
    (hv : Value (center z P) (center z (G*Q)) 12 512 (25+j) v) :
    AtIndex (corner 9 U) (pull (C z+X*p) G*corner 12 V) 9 64 j v := by
  have ht := r.read (by decide) (h.read_first hj hg hv)
  rw [map_mul,r.second] at ht
  have hh : zoom 5 1 V = x K^60*corner 12 V := zoom_eq (m := 60) h.last.second
  exact ht.zoom_to (by decide) h.last.ap h.last.bp h.last.first
    (n := 60) (by rw [map_mul,compose,hh,mul_left_comm]) (by omega) (by decide)
 
/-- The two changes of coordinates together have the shape
    (x, p(x)+x^6 W). The gap d is measured from the simple root to the triple root. -/
structure Terminal (P Q U V : Plane K) (p : K[X]) (z u J d : K) : Prop where
  root : p.eval 0 = z
  dn : d ≠ 0
  un : u ≠ 0
  fork : Fork P Q z u J (p.coeff 1) (p.coeff 1-d)
  first : pull p P = x K^57*U
  second : pull p Q = x K^76*V
  bp : Bound (dir (-1) 5) U 45
  bq : Bound (dir (-1) 5) V 60
  pair : EndForm 3 4 3 1 (border U) (border V) (u*d) J
  equation : localJac 3 4 U V = MvPolynomial.C J
  read : ∀ {G : Plane K} {j : ℕ} {v : K}, j ≤ 12 → (j = 12 → (border G).eval z = 0) →
    Value (center z P) (center z (G*Q)) 12 512 (25+j) v →
      AtIndex U (pull p G*V) 9 64 j v
  nonzero : J ≠ 0 → ∀ {v : K}, AtIndex U V 9 64 0 v → v ≠ 0

theorem Scene.terminal (g : Scene P Q R f l J) (hz : z ∈ f.roots.toFinset) :
    ∃ U V p d, Terminal P Q U V p z (amplitude f 4 z) J d := by
  obtain ⟨w,a,U,V,h⟩ := g.site hz
  obtain ⟨p,r⟩ := DoubleOctuple.move h.path
  have hp : (C z+X*p).coeff 1 = w := by
    simpa [coeff_add,coeff_C,coeff_X_mul,coeff_zero_eq_eval_zero] using r.root
  refine ⟨corner 9 U,corner 12 V,C z+X*p,w-a,by simp,?_,h.un,?_,?_,?_,?_,?_,h.pair,
    h.equation,h.read r,fun hj _ hv => h.nonzero hj hv⟩
  · exact sub_ne_zero.mpr h.sep
  · rw [hp,sub_sub_cancel]; exact h.toFork
  · have hp₁ : zoom 1 1 (center z P) = x K^12*inner 12 z P :=
      zoom_eq (m := 12) h.tie.first
    have hp₂ : zoom 5 1 U = x K^45*corner 9 U := zoom_eq (m := 45) h.last.first
    rw [← compose,hp₁,map_mul,map_pow,DoubleOctuple.slide_x,r.first,map_mul,map_pow,
      show zoom 5 1 (x K) = x K by rw [zoom,subst_x,pow_one],hp₂,← mul_assoc,← pow_add]
  · have hq₁ : zoom 1 1 (center z Q) = x K^16*inner 16 z Q :=
      zoom_eq (m := 16) h.tie.second
    have hq₂ : zoom 5 1 V = x K^60*corner 12 V := zoom_eq (m := 60) h.last.second
    rw [← compose,hq₁,map_mul,map_pow,DoubleOctuple.slide_x,r.second,map_mul,map_pow,
      show zoom 5 1 (x K) = x K by rw [zoom,subst_x,pow_one],hq₂,← mul_assoc,← pow_add]
  · exact (Cluster.top h.last.first h.last.bp h.chart.first.ne).bound
  · exact (Cluster.top h.last.second h.last.bp h.chart.second.ne).bound

end J2.Five400
