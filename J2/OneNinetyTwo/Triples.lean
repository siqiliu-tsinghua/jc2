module

public import J2.OneNinetyTwo.Cancel
public import J2.Twin.Input

/-! # The two fourfold centers above the (144,192) crossing -/

@[expose] public section
noncomputable section
namespace J2.OneNinetyTwo
open MvPolynomial Cluster

variable {K : Type*} [Field K] {P Q U H : Plane K} {r l : ℕ} {a b t p z : K}

theorem normalize (hu : Bound (mixed 7 1) P (↑(r*16:ℕ)))
    (hw : Bound (mixed 4 1) P (↑(r*4:ℕ)))
    (he : face (mixed 7 1) (↑(r*16:ℕ)) P = C a*U^r) (ha : a ≠ 0)
    (hf : face (mixed 4 1) (↑(r*4:ℕ)) P = C b*H^r)
    (hp : p ≠ 0) (ht : col U = Polynomial.C p*base t) :
    let F := reindex (mixed 7 1) (↑(r*16:ℕ)) 1 P
    ∃ c : K, c ≠ 0 ∧ border (C c*F) = base t^r ∧
      Bound (inward 3 1) (C c*F) (-((3:ℤ)*↑(r*4:ℕ))) ∧
      border (focus 3 1 (r*4) (C c*F)) = Polynomial.C (c*b)*(col H)^r := by
  let c := (a*p^r)⁻¹
  have hn := mul_ne_zero ha (pow_ne_zero r hp)
  obtain ⟨h₁,h₂⟩ := Bound.integral_gap (u := 4) (d := 3) hu hw (n := r*4) (by omega)
  refine ⟨c,inv_ne_zero hn,?_,h₁.C_mul _,?_⟩
  · rw [map_mul,border_C,hu.border_reindex]
    change _ * col (face _ _ P) = _
    rw [he,map_mul,col_C,map_pow,ht,mul_pow,← mul_assoc (Polynomial.C a),← map_pow,← map_mul,
      ← mul_assoc,← map_mul,show c*(a*p^r) = 1 from inv_mul_cancel₀ hn,map_one,one_mul]
  · rw [show (4:ℤ)+↑(3:ℕ) = 7 from rfl] at h₂
    rw [focus,Nat.cast_one,reindex_C_mul,h₂,map_mul,border_C,hw.border_reindex]
    change _ * col (face _ _ P) = _
    rw [hf,map_mul,col_C,map_pow,← mul_assoc,← map_mul]

theorem triples [CharZero K] [IsAlgClosed K]
    (h : Branch P Q H z 48 3 4 12 4 4 1 4 3 3)
    (s : PositiveSide P Q U 3 4 48 40 8 12 4 7 1 l 16 6) : False := by
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := h.powers
  obtain ⟨a',b',ha',hb',he,hf⟩ := s.powers
  obtain ⟨J,hj,hJ⟩ := h.minimal.keller
  have ho (β : K) : 4 ∣ (col U).rootMultiplicity β :=
    h.inherit_step.order (later_mixed (by decide) (by decide : 1*4 < 7*1)) s.first
      he ha' s.nz (μ := fun F => ((col F).rootMultiplicity β:ℤ)) (Opposite.scales_col β) rfl
  obtain ⟨p,t,hp,ht,hU⟩ := Twin.two_equal (by decide : 0 < 4) s.col_ne s.col_degree s.col_zero ho
  have hU' : col U = Polynomial.C p*base t := by simp only [base,map_zero,sub_zero,hU]
  have hu : Bound (mixed 7 1) P (↑(3*16:ℕ)) := s.first.bound
  have hv : Bound (mixed 7 1) Q (↑(4*16:ℕ)) := s.second.bound
  obtain ⟨c,hc,hP,hP',hP''⟩ := normalize hu h.leading_left.bound he ha' h₁ hp hU'
  obtain ⟨d,hd,hQ,hQ',hQ''⟩ := normalize hv h.leading_right.bound hf hb' h₂ hp hU'
  have h₃ := hu.column
  have h₄ := hv.column
  rw [h.degrees.left] at h₃
  rw [h.degrees.right] at h₄
  have g : Pair (C c*reindex (mixed 7 1) (↑(3*16:ℕ)) 1 P)
      (C d*reindex (mixed 7 1) (↑(4*16:ℕ)) 1 Q) t (c*d*(-1*J)) := by
    refine ⟨ht,by simp [hc,hd,hj],hP,hQ,h₃.C_mul _,h₄.C_mul _,?_⟩
    rw [localJac_scale]
    have hsrc : localJac 48 64 (reindex (mixed 7 1) (↑(3*16:ℕ)) 1 P)
        (reindex (mixed 7 1) (↑(4*16:ℕ)) 1 Q) = C (-1*J)*x K^106 :=
      by simpa using column_source hu hv hJ
    rw [hsrc,← mul_assoc,← map_mul]
  exact g.cancel hP' hQ' h.col_ne h.col_degree h.col_order hP'' hQ''

end J2.OneNinetyTwo
