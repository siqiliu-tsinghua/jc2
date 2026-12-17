module

public import J2.OneNinetySix.Reverse

/-! # The conjugate triples at slope 16/7 in degrees 336 and 392 -/

@[expose] public section
noncomputable section
namespace J2.TripleSeven
open MvPolynomial Cover OneForty Residue Sixfold

variable {K : Type*} [Field K] {P Q H : Plane K} {z a t b c d J : K} {e r s : ℕ}

def Ratio (r s : ℕ) := r = 7 ∧ s = 12 ∨ r = 5 ∧ s = 14

theorem Ratio.sum (h : Ratio r s) : r+s = 19 := by rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

/-- The start and the lower bound retain the nonzero corner after undoing
the two integral translations. The opposite end remembers two more shifts. -/
structure Side (P : Plane K) (e : ℕ) (a t b c d : K) : Prop where
  cover : Cyclic P 2 (e*7)
  reg : RegularAt P (e*7) c d
  start : Starts (near a t b P) (e*3)
  low : Bound (inward 16 7) (near a t b P) (-(↑(48*e:ℕ):ℤ))

structure Input (r s : ℕ) (P Q : Plane K) (a t b c d J : K) : Prop where
  ratio : Ratio r s
  left : Side P r a t b c d
  right : Side Q s a t b c d
  an : a ≠ 0
  jn : J ≠ 0
  eqn : localJac (↑(r*7:ℕ)) (↑(s*7:ℕ)) P Q = C J*x K^128

theorem input [CharZero K] [IsAlgClosed K] (hr : Ratio r s)
    (h : Branch P Q H z 28 r s 21 7 7 2 7 5 3) :
    ∃ (U V : Plane K) (a t b c d J : K), Input r s U V a t b c d J := by
  obtain ⟨U,V,J,g,c,d,h₁,h₂⟩ := Cover.input_keep h (by decide) rfl (by decide) (by decide)
    (by rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num <;> intros <;> omega) (R := fun F G => ∃ p q, RegularAt F (r*7) p q ∧ RegularAt G (s*7) p q)
    (fun v w => ⟨0,0,originalAt h.leading_left.bound v,originalAt h.leading_right.bound w⟩)
    (by
      rintro F G l w hl ⟨c,d,hF,hG⟩ hw
      exact ⟨_,_,hF.shift hl hw,hG.shift hl hw⟩)
  obtain ⟨a,ha,ho,_⟩ := Cover.orbit h
  have hi : 1 < r ∧ r < s ∧ Nat.Coprime r s ∧
      Sieve.children r s 7 5 3 (Sieve.survives r s 3) = false := by
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  have hh := g.chart (ho a rfl) (by decide) hi.1 hi.2.1 hi.2.2.1 (by decide) (by rw [hr.sum]; decide)
  obtain ⟨F,G,path,_,tie⟩ := hh.forced hi.2.2.2 (a := 16) (b := 7) (by decide)
    (by rw [hr.sum])
  obtain ⟨t,b,rfl,rfl⟩ := Sixfold.quadratic path tie (by decide)
  rw [at_center,at_center] at tie
  refine ⟨U,V,a,t,b,c,d,J,hr,⟨⟨g.left,g.first⟩,h₁,?_,by convert tie.first using 1; omega⟩,
    ⟨⟨g.right,g.second⟩,h₂,?_,by convert tie.second using 1; omega⟩,ha,g.axis.jn,by simpa only [hr.sum] using g.axis.equation⟩
  · rw [← at_center]; exact hh.first.shift (by simp)
  · rw [← at_center]; exact hh.second.shift (by simp)

theorem Input.source [CharZero K] (g : Input r s P Q a t b c d J) :
    jac (result a t b r P) (result a t b s Q) = C (-J/(2:ℕ))*offset a b := by
  have hh := g.left.cover.source g.right.cover (by decide) g.eqn (j := 1)
    (by rcases g.ratio with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl)
  have hc : jac (x K+C t) (offset a b) = 1 := by simp [jac,offset,x,y]
  rw [result,result,change,jac_subst,hc,mul_one,hh,pow_one,map_mul,subst_C,subst_y]

structure Region (F : Plane K) (e : ℕ) : Prop where
  outer : Bound (dir 1 2) F (↑(e*7:ℕ))
  inner : Bound (dir 7 (-2)) F e
  corner : entry F e (e*3) ≠ 0

theorem Side.region [CharZero K] (h : Side P e a t b c d) (ha : a ≠ 0) (he : 0 < e) :
    Region (result a t b e P) e := by
  have hr := read_cover h.cover ha (by decide : 2 < 7*2) (n := e) (m := 48*e) (by omega)
    (show zoom (7*2+2) 7 (near a t b P) = _ from zoom_eq (a := 16) (b := 7) h.low)
  refine ⟨h.cover.back_bound.subst ((bound_x _ _).add ((bound_C _ _).mono (by decide)))
    (((bound_y _ _).add ((bound_C _ _).mono (by decide))).add
      ((((bound_x _ _).pow 2).C_mul _).mono (by decide))),hr.bound,?_⟩
  have hw : Bound (inward 16 7) (near a t b P) (-(16*(↑(e*3:ℕ):ℤ))) := by
    convert h.low using 1; omega
  have hd := h.start.column_degree (a := 16) (b := 7) (by decide) (by decide) hw
  rw [show (↑(16:ℕ):ℤ)*(↑(e*3:ℕ)) = ↑(48*e:ℕ) by omega] at hd
  intro hz
  have hh := (hr.entry_iff ha (i := e) (j := e*3) (by rw [wt_dir,idx_left,idx_right]; omega)).mp hz
  rw [← hd] at hh
  rw [Polynomial.coeff_natDegree,Polynomial.leadingCoeff_eq_zero] at hh
  rw [hh,Polynomial.natDegree_zero] at hd
  omega

end J2.TripleSeven
