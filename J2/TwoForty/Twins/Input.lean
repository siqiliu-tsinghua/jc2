module

public import J2.Twin.Away

/-! # Normalization across an integral gap of five -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Twins
open MvPolynomial Poles Twin Residue

variable {K : Type*} [Field K] {P Q U V H : Plane K} {f : Polynomial K} {J t u z : K}
    {n r k l : ℕ}

theorem initial_dilate (h : Bound (inward ↑(5:ℕ) ↑(1:ℕ)) P (-((↑(5:ℕ):ℤ)*n))) (u c : K) :
    border (child 5 1 n (dilate u (u^5) c P)) =
      Polynomial.C (c*u^(5*n))*border (child 5 1 n P) := by
  have he {S : Plane K} (hs : Bound (inward ↑(5:ℕ) ↑(1:ℕ)) S (-((↑(5:ℕ):ℤ)*n))) :
      zoom 5 1 S = x K^(5*n)*child 5 1 n S := by
    rw [← Nat.cast_mul] at hs
    simpa only [child,Nat.cast_mul] using zoom_eq hs
  have he' : zoom 5 1 (dilate u (u^5) c P) = dilate u 1 c (zoom 5 1 P) := by
    simp only [zoom,dilate,map_mul,map_pow,subst_subst,subst_x,subst_y,subst_C,pow_one,
      mul_pow,map_one,one_mul]
    ring_nf
  rw [he (h.dilate _ _ _),he h] at he'
  conv_rhs at he' => unfold dilate
  rw [map_mul (subst _ _),map_pow (subst _ _),subst_x,mul_pow,map_one,one_mul,
    show C c * (C u ^ (5*n) * x K ^ (5*n) *
        subst (C u*x K) (y K) (child 5 1 n P)) =
      x K^(5*n) * dilate u 1 (c*u^(5*n)) (child 5 1 n P) by
      simp only [dilate,map_mul,map_pow,map_one,one_mul]; ring] at he'
  rw [mul_left_cancel₀ (pow_ne_zero _ (X_ne_zero 0 : x K ≠ 0)) he',border_dilate]
  simp

open Polynomial in
theorem scale_five {p q a : K} {f : Polynomial K}
    (h : Bound (inward ↑(5:ℕ) ↑(1:ℕ)) P (-((↑(5:ℕ):ℤ)*↑(r*5:ℕ)))) (ht : t ≠ 0) (hu : u^5 = t)
    (hp : p ≠ 0) (ha : a ≠ 0) (hf : f.Monic) (hd : f.natDegree = 5)
    (hP : border P = Polynomial.C p*(Polynomial.C a*(Polynomial.X^5*(Polynomial.X+Polynomial.C t)^5))^r)
    (hQ : border (child 5 1 (r*5) P) = Polynomial.C q*f^r) :
    ∃ c : K, c ≠ 0 ∧ border (dilate u t c P) = base K^r ∧
      border (child 5 1 (r*5) (dilate u t c P)) = f^r := by
  let c := (p*(a*t^10)^r)⁻¹
  have hn := mul_ne_zero hp (pow_ne_zero r (mul_ne_zero ha (pow_ne_zero 10 ht)))
  have he : border (dilate u t c P) = base K^r := by
    have hh : Polynomial.C t*Polynomial.X + Polynomial.C t =
        Polynomial.C t*(Polynomial.X+1) := by ring
    rw [border_dilate,hP,mul_comp,C_comp,pow_comp,mul_comp,C_comp,mul_comp,pow_comp,
      X_comp,pow_comp,add_comp,X_comp,C_comp,hh,mul_pow (Polynomial.C t),mul_pow (Polynomial.C t),mul_mul_mul_comm,
      ← pow_add,← map_pow,← mul_assoc (Polynomial.C a),← map_mul,mul_pow,← map_pow,
      ← mul_assoc (Polynomial.C p),← map_mul,← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul]
    rfl
  refine ⟨c,inv_ne_zero hn,he,?_⟩
  have htop : (border (child 5 1 (r*5) (dilate u t c P))).coeff (r*5) = 1 := by
    exact ((h.dilate u t c).initial_top (by decide)).trans (by rw [he,base_coefficient])
  rw [← hu,initial_dilate h,hQ,← mul_assoc,← map_mul] at htop ⊢
  have hfd : (f^r).natDegree = r*5 := by rw [natDegree_pow,hd]
  rw [Polynomial.coeff_C_mul,← hfd,(hf.pow _).coeff_natDegree,mul_one] at htop
  rw [hfd] at htop
  rw [htop,map_one,one_mul]

abbrev UpperPair (P Q : Plane K) (J : K) :=
  Upper 20 30 3 9 P Q (base K^2) (base K^3) J

structure Left (P Q : Plane K) (f : Polynomial K) (J : K) : Prop where
  lowP : Bound (inward ↑(5:ℕ) ↑(1:ℕ)) P (-((↑(5:ℕ):ℤ)*↑(10:ℕ)))
  lowQ : Bound (inward ↑(5:ℕ) ↑(1:ℕ)) Q (-((↑(5:ℕ):ℤ)*↑(15:ℕ)))
  side : Side (child 5 1 10 P) (child 5 1 15 Q) f J 5 4
  clock : ∃ S, Clock 4 5 f S 1
  zero : f.rootMultiplicity 0 = 1

theorem setup (h₁ : border P = base K^2) (h₂ : border Q = base K^3)
    (hp : Bound (inward ↑(5:ℕ) ↑(1:ℕ)) P (-((↑(5:ℕ):ℤ)*↑(10:ℕ))))
    (hq : Bound (inward ↑(5:ℕ) ↑(1:ℕ)) Q (-((↑(5:ℕ):ℤ)*↑(15:ℕ))))
    (hu : border (child 5 1 10 P) = f^2) (hv : border (child 5 1 15 Q) = f^3)
    (hn : J ≠ 0) (he : localJac 60 90 P Q = C J*x K^141)
    (hm : f.Monic) (hd : f.natDegree = 5) (hc : ∃ S, Clock 4 5 f S 1)
    (hz : f.rootMultiplicity 0 = 1) : UpperPair P Q J ∧ Left P Q f J := by
  have ht : (base K^2).natDegree = 20 := by rw [Polynomial.natDegree_pow,base_degree]
  have ho : (base K^2).rootMultiplicity 0 = 10 := by rw [order_pow base_monic.ne_zero,base_order]
  have hf := (base_monic (K := K)).pow 2
  refine ⟨⟨h₁,h₂,hf.ne_zero,(base_monic.pow 3).ne_zero,by decide,by decide,ht,
    not_full_of_order hf.ne_zero (by rw [ho]; decide) (by rw [ho,ht]; decide),by decide,
    by decide,by intro i hi hi'; omega,hn,he⟩,hp,hq,
    ⟨by decide,by decide,hm,hd,hu,hv,hn,?_⟩,hc,hz⟩
  simpa [child] using inward_source hp hq he

theorem input [CharZero K] [IsAlgClosed K]
    (h : Branch P Q H z 80 2 3 20 5 5 1 5 4 k)
    (s : PositiveSide P Q U 2 3 80 70 10 20 5 10 1 l 30 9) :
    ∃ (A B : Plane K) (f : Polynomial K) (J : K), UpperPair A B J ∧
      Left A B f J ∧ Level (dir 1 11) A 20 ∧ f.rootMultiplicity (z^5) = k := by
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := h.powers
  obtain ⟨a',b',ha',hb',he,hf⟩ := s.powers
  obtain ⟨J,hj,hJ⟩ := h.minimal.keller
  have ho (β : K) : 5 ∣ (col U).rootMultiplicity β :=
    h.inherit_step.order (later_mixed (by decide) (by decide : 1*5 < 10*1)) s.first
      he ha' s.nz (μ := fun F => ((col F).rootMultiplicity β:ℤ)) (Opposite.scales_col β) rfl
  obtain ⟨p,t,hp,ht,hU⟩ := twin_factor s.col_ne s.col_degree s.col_zero ho
  have hu : Bound (mixed 10 1) P (↑(60:ℕ)) := s.first.bound
  have hv : Bound (mixed 10 1) Q (↑(90:ℕ)) := s.second.bound
  have hw : Bound (mixed 5 1) P (↑(10:ℕ)) := h.leading_left.bound
  have hx : Bound (mixed 5 1) Q (↑(15:ℕ)) := h.leading_right.bound
  obtain ⟨h₃,h₄⟩ := Bound.integral_gap (u := 5) (d := 5) hu hw (n := 10) rfl
  obtain ⟨h₅,h₆⟩ := Bound.integral_gap (u := 5) (d := 5) hv hx (n := 15) rfl
  obtain ⟨v,ht'⟩ := IsAlgClosed.exists_pow_nat_eq t (by decide : 0 < 5)
  have hv' : v ≠ 0 := fun hz => ht (by rw [← ht',hz]; norm_num)
  have hmon := GD.unit_monic h.col_ne
  have hd := (GD.unit_degree h.col_ne).trans h.col_degree
  obtain ⟨c,hc,ec,fc⟩ := scale_five (r := 2) (q := a*(col H).leadingCoeff^2) h₃ ht ht' ha' hp hmon hd
    (by
      rw [show (5:ℤ)+↑(5:ℕ)=10 from rfl,hu.border_reindex]
      change col (face (mixed 10 1) (↑(60:ℕ)) P) = _
      rw [show face (mixed 10 1) (↑(60:ℕ)) P = _ from he,map_mul,col_C,map_pow,hU])
    (by
      rw [show child 5 1 (2*5) _ = _ from h₄, hw.border_reindex]
      change col (face (mixed 5 1) (↑(10:ℕ)) P) = _
      rw [show face (mixed 5 1) (↑(10:ℕ)) P = _ from h₁,map_mul,col_C,map_pow,recover h.col_ne])
  obtain ⟨d,hd',ed,fd⟩ := scale_five (r := 3) (q := b*(col H).leadingCoeff^3) h₅ ht ht' hb' hp hmon hd
    (by
      rw [show (5:ℤ)+↑(5:ℕ)=10 from rfl,hv.border_reindex]
      change col (face (mixed 10 1) (↑(90:ℕ)) Q) = _
      rw [show face (mixed 10 1) (↑(90:ℕ)) Q = _ from hf,map_mul,col_C,map_pow,hU])
    (by
      rw [show child 5 1 (3*5) _ = _ from h₆,hx.border_reindex]
      change col (face (mixed 5 1) (↑(15:ℕ)) Q) = _
      rw [show face (mixed 5 1) (↑(15:ℕ)) Q = _ from h₂,map_mul,col_C,map_pow,recover h.col_ne])
  have hsrc : localJac 60 90 (reindex (mixed 10 1) 60 1 P) (reindex (mixed 10 1) 90 1 Q) =
      C (-1*J)*x K^141 := by simpa using column_source hu hv hJ
  have ⟨hA,hB⟩ := setup ec ed (h₃.dilate _ _ _) (h₅.dilate _ _ _) fc fd
    (by simp [hc,hd',ht,hv',hj]) (localJac_dilate hsrc v t c d) hmon hd
    (Clock_scaled h.col_clock (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr h.col_ne)))
    (by rw [GD.unit_order h.col_ne]; have := h.col_zero; omega)
  have htop := hu.column
  rw [h.degrees.left] at htop
  exact ⟨_,_,_,_,hA,hB,htop.dilate _ _ _,by rw [GD.unit_order h.col_ne,h.col_order]⟩

end J2.TwoForty.Twins
