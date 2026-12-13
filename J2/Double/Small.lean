module

public import J2.Double.Reduce
public import J2.Coefficients.Division

/-! # Reduction to the square root, remainder and quotient -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Double

variable {K : Type*} [Field K] {P Q S T L : Plane K} {d m γ i j t : ℕ}
  {G f : Polynomial K} {J : K}

/-- T has been corrected by a possible multiple of X^(2d).
The unordered roots of the new border are still available. -/
structure Small (d m γ i j t : ℕ) (S T L : Plane K) (G : Polynomial K) (J : K) : Prop where
  monic : MonicY S m
  next : slice S (m-1) = 0
  marked : ∃ z : K, (border S).rootMultiplicity z = t
  shifted : (border S).eval (G.eval 0) ≠ 0
  border_zero : border T = 0
  gp : G.natDegree ≤ γ
  sw : Level (dir 1 γ) S m
  tw : Level (dir 1 γ) T (2*m)
  ht : Bound (axis 1) T ((m:ℤ)-1)
  hl : Bound (axis 1) L ((m:ℤ)-2)
  hr : Bound (axis 1) (T^2-S*L) ((m:ℤ)-1)
  jn : J ≠ 0
  equation : C J*(x K^i*moveY G^j) =
    C (3:K)*(localJac (2*d) (3*d) T L - localJac d (4*d) S (T^2-S*L))

theorem residual_bound (hm : 0 < m) (ht : Bound (axis 1) T ((m:ℤ)-1))
    (hr : Bound (axis 1) (T^2-S*L) ((m:ℤ)-1)) (c : K) (d : ℕ) :
    Bound (axis 1) ((T+C c*x K^(2*d))^2-S*L) ((m:ℤ)-1) := by
  have hw : Bound (axis 1) (C c*x K^(2*d)) 0 :=
    (((bound_x _ _).pow _).C_mul _).mono (by simp [axis])
  rw [show (T+C c*x K^(2*d))^2-S*L = T^2-S*L+T*(C c*x K^(2*d))+
    T*(C c*x K^(2*d))+(C c*x K^(2*d))^2 by ring]
  have hu := (ht.mul hw).mono (show (m:ℤ)-1+0 ≤ m-1 by omega)
  exact ((hr.add hu).add hu).add ((hw.pow 2).mono (by omega))

variable [CharZero K]

theorem Depressed.small (h : Depressed d m γ i j t P Q f G J)
    (hm : 0 < m) (hd : 0 < d) (hc : Nat.Coprime m d)
    (hw : d ≤ m*γ) (hj : j+2 ≤ 2*m) :
    ∃ S T L : Plane K, Small d m γ i j t S T L G J := by
  have hγ : (0:ℤ) < γ := by exact_mod_cast h.slope
  have hp : MonicY P (2*m) := ⟨h.hp.axis_of_level hγ,h.topP⟩
  have hq : MonicY Q (3*m) := ⟨h.hq.axis_of_level hγ,h.topQ⟩
  obtain ⟨S,hs,hsw,hn,hr⟩ := hp.square_root h.hp hm h.nextP
  have hsb := hs.border_sqrt h.degree h.monic hm h.first hr
  let T := C (2:K)⁻¹*(P-S^2)
  have ht : Bound (axis 1) T ((m:ℤ)-1) := hr.C_mul _
  have htw : Level (dir 1 γ) T (2*m) := (h.hp.sub hsw.square_level).C_mul _
  have he : P = S^2+C (2:K)*T := by
    rw [show T = _ from rfl,← mul_assoc,← map_mul,mul_inv_cancel₀ (by norm_num),
      map_one,one_mul,add_sub_cancel]
  have htb : border T = 0 := by
    rw [show T = _ from rfl,map_mul,map_sub,map_pow,h.first,hsb,sub_self,mul_zero]
  obtain ⟨L,hl,hr'⟩ := hs.divide hm (ht.pow 2)
  have hL : Bound (axis 1) L ((m:ℤ)-2) := hl.mono (by omega)
  have hb : Bound (axis 1) (localJac (2*d) (3*d) P Q) (2*(m:ℤ)-2) := by
    rw [h.equation]
    apply ((((bound_x _ _).pow _).mul ((bound_moveY G).pow _)).C_mul _).mono
    simp only [axis,show (0:Fin 2) ≠ 1 by decide,ite_false,mul_zero,mul_one]
    omega
  obtain ⟨c,hc'⟩ := reduce_pair hm hc hp hq he hs ht hL hr' hb
  refine ⟨S,T+C c*x K^(2*d),L,hs,hn,?_,?_,?_,h.gp,hsw,htw.add ?_,
    ht.add ?_,hL,residual_bound hm ht hr' _ _,h.jn,h.equation.symm.trans hc'⟩
  · rw [hsb]; exact h.marked
  · rw [hsb]; exact h.at_shift
  · simp [htb,hd.ne']
  · apply (((bound_x _ _).pow _).C_mul _).mono
    rw [dir_zero,dir_one,mul_one,← Nat.cast_mul, mul_assoc]
    exact_mod_cast Nat.mul_le_mul_left 2 hw
  · exact (((bound_x _ _).pow _).C_mul _).mono (by simp [axis]; omega)

theorem Pair.small (h : Pair d m γ i j t P Q f J) (hm : 0 < m) (hd : 0 < d)
    (hc : Nat.Coprime m d) (hw : d ≤ m*γ) (hj : j+2 ≤ 2*m) :
    ∃ S T L : Plane K, ∃ G : Polynomial K, Small d m γ i j t S T L G J := by
  obtain ⟨U,V,g,G,h'⟩ := h.depress hm
  obtain ⟨S,T,L,hh⟩ := h'.small hm hd hc hw hj
  exact ⟨S,T,L,G,hh⟩

end J2.Double
