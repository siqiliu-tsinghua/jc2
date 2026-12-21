module

public import J2.Pair400.Pencil

/-! # 沿近似曲线清去物理坐标中的分母 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open TwoRoots
variable {D E : K[X]} {u v : RatPlane K}

theorem regular_div (hd : embed K R ≠ 0) (hr : R ∣ U) (hu : Clears U u) :
    Clears U (u/embed K R) := by
  obtain ⟨n,P,hp⟩ := hu
  obtain ⟨S,rfl⟩ := hr
  refine ⟨n+1,S*P,?_⟩
  rw [pow_succ,map_mul (embed K) S P,← hp,map_mul]
  field_simp

def Near (U : Plane K) (u : RatPlane K) (P : Plane K) : Prop :=
  ∃ w, Clears U w ∧ u = embed K P + χ K^5*w

theorem Near.of_poly (U P : Plane K) : Near U (embed K P) P :=
  ⟨embed K 0,Clears.of_poly _ _,by simp⟩

theorem Near.add (h : Near U u P) (k : Near U v Q) : Near U (u+v) (P+Q) := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := k
  exact ⟨s+t,hs.add ht,by rw [map_add]; ring⟩

theorem Near.mul (h : Near U u P) (k : Near U v Q) : Near U (u*v) (P*Q) := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := k
  have hu := ((Clears.of_poly U P).add ((Clears.of_poly U (x K^5)).mul hs))
  refine ⟨s*embed K Q+(embed K P+embed K (x K^5)*s)*t,
    (hs.mul (Clears.of_poly ..)).add (hu.mul ht),?_⟩
  rw [map_mul,map_pow]
  unfold χ
  ring

theorem Near.pow (h : Near U u P) (n : ℕ) : Near U (u^n) (P^n) := by
  induction n with
  | zero => simpa using Near.of_poly U (1:Plane K)
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Near.line (h : Near U u (along E)) (p : K[X]) :
    Near U (atLine (ι K) u p) (along (p.comp E)) := by
  unfold atLine
  induction p using Polynomial.induction_on' with
  | add _ _ hf hg =>
    simp only [add_comp,map_add]
    exact hf.add hg
  | monomial i c =>
    simp only [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,map_mul,
      map_pow,along_C,along_X,at_C,at_x]
    exact (Near.of_poly _ _).mul (h.pow i)
def sieve (d : K) (T : Plane K) := den d T*T^10

theorem near_first (hd : d ≠ 0) (hn : embed K (den d (tube D)) ≠ 0)
    (he : GD.Agree 5 E (X*D^2*(E-C d))) :
    Near (sieve d (tube D)) (embed K (place (tube D))/embed K (den d (tube D))) (along E) := by
  obtain ⟨A,hA⟩ := tube_first hd he
  refine ⟨_,regular_div hn (dvd_mul_right ..) (Clears.of_poly _ A),?_⟩
  have ha := congrArg (embed K) hA
  rw [map_sub,map_mul,map_mul,map_pow] at ha
  unfold χ
  field_simp
  linear_combination ha

theorem regular_second (hd : d ≠ 0) (hn : embed K (den d (tube D)) ≠ 0)
    (ht : embed K (tube D) ≠ 0) (he : GD.Agree 5 E (X*D^2*(E-C d)))
    (hh : GD.Agree 5 D (aim d p (X*D^2) E)) :
    Clears (sieve d (tube D)) (levelY (ι K) p (embed K (den d (tube D)))
      (embed K (place (tube D))) (embed K (tube D))) := by
  obtain ⟨s,hs,hs'⟩ := (near_first hd hn he).line p
  obtain ⟨A,hA⟩ := tube_second hh
  have ha := congrArg (embed K) hA
  rw [map_add,map_mul,map_mul,map_pow] at ha
  let τ := den d (tube D)
  have hj := ((Clears.of_poly _ A).add ((Clears.of_poly _ τ).mul hs)).mul
    (Clears.of_poly _ (τ^9))
  have ht' : embed K (tube D^10) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ht
  suffices levelY (ι K) p (embed K τ) (embed K (place (tube D))) (embed K (tube D)) =
      (embed K A+embed K τ*s)*embed K (τ^9)/embed K (tube D^10) by
    rw [show den d (tube D) = τ from rfl,this]
    exact regular_div ht' (dvd_mul_left ..) hj
  unfold levelY τ
  rw [hs',mul_add,← add_assoc,ha,place,map_mul,map_pow,map_pow,map_pow]
  have hx := sx_ne K
  unfold χ
  field_simp

end J2.Pair400
