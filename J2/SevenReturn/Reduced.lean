module

public import J2.SevenReturn.Twenty

/-! # The adjusted pair and its monic quartic approximation -/

@[expose] public section
noncomputable section
namespace J2.SevenReturn
open MvPolynomial TwinTwelve Residue CommonRow

variable {K : Type*} [Field K] {P Q S T V U R W : Plane K} {J L N a b c d t : K}
    {m n e k i j : ℕ} {f g : Polynomial K}

structure Reduced (P Q : Plane K) : Prop where
  pu : Bound (dir 1 4) P 32
  pr : Bound (dir 1 (-1)) P 2
  qu : Bound (dir 1 4) Q 48
  qr : Bound (dir 1 (-1)) Q 3
  monic : MonicY P 8
  pp : border (rev 32 P) = lead K^2
  qq : border (rev 48 Q) = lead K^3
  agree : x K^60 ∣ (rev 48 Q)^2-(rev 32 P)^3

variable [CharZero K] [IsAlgClosed K]

theorem reduce (h : Scaled 1 4 3 P Q J L N a b c) :
    ∃ P Q, Reduced P Q ∧ jac P Q = rhs J L N a b c := by
  obtain ⟨i,j,s,he⟩ := choose h
  have hp : Bound (dir 1 4) P 32 := h.left.upper
  have hq : Bound (dir 1 4) Q 48 := h.right.upper
  have hb := normalized h
  refine ⟨P+C s,adjust i j P Q,⟨hp.add ((bound_C _ _).mono (by decide)),
    h.left.right.add ((bound_C _ _).mono (by decide)),
    (hq.add ((hp.C_mul i).mono (by decide))).add ((bound_C _ _).mono (by decide)),
    (h.right.right.add ((h.left.right.C_mul _).mono (by decide))).add ((bound_C _ _).mono (by decide)),
    h.left.monic.add (bound_C _ _) (by decide),?_,?_,he⟩,?_⟩
  · rw [map_add,rev,reindex_C,map_add]
    simpa using hb.left
  · rw [adjust,map_add,map_add,map_add,rev,reindex_C_mul,reindex_C,hp.reindex_raise (by decide)]
    simpa using hb.right
  simp [adjust,jac_add_left,jac_add_right,jac_C_mul_right,h.source_eq]

theorem Reduced.root (h : Reduced P Q) :
    ∃ V, MonicY V 4 ∧ Bound (dir 1 4) V 16 ∧ border (rev 16 V) = lead K ∧
      Low (P-V^2) 4 ∧ x K^20 ∣ rev 32 (P-V^2) ∧ Bound (dir 1 (-1)) V 1 := by
  obtain ⟨V,hm,hv,hl⟩ := h.monic.free_root (m := 4) (γ := 4) h.pu (by decide)
  have h₀ : Bound (dir 1 4) V 16 := hv
  have he : rev 32 (P-V^2) = rev 32 P-(rev 16 V)^2 := by
    rw [map_sub]
    exact congrArg (rev 32 P-·) (h₀.reindex_pow 1 2)
  have hs : Low (rev 32 P-(rev 16 V)^2) 4 := he ▸ reindex_y _ hl
  have ht : border (rev 16 V) = lead K := (hm.invert hv).border_sqrt lead_degree lead_monic (by decide) h.pp hs
  have hw := inward_bound h.pu h.pr
  have hd := reach_twenty h.pp h.qq ht hw hs h.agree
  refine ⟨V,hm,h₀,ht,hl,he.symm ▸ hd,?_⟩
  have hV : Starts (rev 16 V) 3 := by
    exact ⟨by rw [ht]; exact lead_monic.ne_zero,by rw [ht,← row_order_zero,lead_zero]⟩
  have hB := hV.square_bound (start_six h.pp) (by decide)
    (a := 5) (b := 1) hw hd (by decide) (by decide)
  have hR := h₀.invert_level.reverse_slope hB
  rw [h₀.invert_twice] at hR
  exact hR

omit [IsAlgClosed K] [CharZero K] in
theorem tangent_bound {w : Weight} {m : ℤ} (hv : Bound w V m)
    (hp : Bound w P (2*m)) (hq : Bound w Q (3*m)) :
    Bound w (tangent V P Q) (3*m) :=
  ((by simpa using hq.nat_mul 2 : Bound w (2*Q) (3*m)).sub
    (((by simpa using hp.nat_mul 3 : Bound w (3*P) (2*m)).mul hv).mono (by omega))).add
      ((hv.pow 3).mono (by omega))

omit [IsAlgClosed K] [CharZero K] in
theorem rev_tangent (hv : Bound (dir 1 4) V 16) (hp : Bound (dir 1 4) P 32) :
    rev 48 (tangent V P Q) = tangent (rev 16 V) (rev 32 P) (rev 48 Q) := by
  have hm : rev 48 (P*V) = rev 32 P*rev 16 V := hp.reindex_mul hv 1
  have hh : rev 48 (V^3) = rev 16 V^3 := hv.reindex_pow 1 3
  have h₂ : rev 48 (2*Q) = 2*rev 48 Q := by
    simpa [rev] using reindex_int_mul (dir 1 4) 48 1 2 Q
  have h₃ : rev 48 (3*(P*V)) = 3*rev 48 (P*V) := by
    simpa [rev] using reindex_int_mul (dir 1 4) 48 1 3 (P*V)
  rw [tangent,map_add,map_sub,hh,mul_assoc (3:Plane K),h₂,h₃,hm,tangent,mul_assoc (3:Plane K)]

omit [IsAlgClosed K] in
theorem Reduced.short (h : Reduced P Q) (hv : Bound (dir 1 4) V 16)
    (ht : border (rev 16 V) = lead K) (he : x K^20 ∣ rev 32 (P-V^2)) :
    Bound (dir 1 4) (tangent V P Q) 8 := by
  have he' : rev 32 (P-V^2) = rev 32 P-(rev 16 V)^2 := by
    rw [map_sub]
    exact congrArg (rev 32 P-·) (hv.reindex_pow 1 2)
  rw [he'] at he
  have hu := tangent_dvd h.pp h.qq ht lead_monic.ne_zero
    ((pow_dvd_pow (x K) (by decide : 20*2 ≤ 60)).trans h.agree) he
  have hb : Bound (dir 1 4) (tangent V P Q) 48 := tangent_bound hv h.pu h.qu
  rw [← rev_tangent hv h.pu] at hu
  exact weight_back hb hu

omit [IsAlgClosed K] [CharZero K] in
theorem expansion_jac (V P Q : Plane K) :
    2*jac P Q = 2*V*jac V (tangent V P Q) - 3*(P-V^2)*jac V (P-V^2)+
      jac (P-V^2) (tangent V P Q) := by
  have hd (i : Fin 2) (n : ℕ) : pderiv i (n:Plane K) = 0 := by
    rw [← map_natCast (C : K →+* Plane K),pderiv_C]
  have h₁ (i : Fin 2) : pderiv i (1:Plane K) = 0 := by simp
  have h₂ (i : Fin 2) : pderiv i (2:Plane K) = 0 := by simpa using hd i 2
  have h₃ (i : Fin 2) : pderiv i (3:Plane K) = 0 := by simpa using hd i 3
  simp only [tangent,jac,pow_succ,pow_zero,map_add,map_sub,Derivation.leibniz,
    h₁,h₂,h₃,smul_eq_mul]
  ring

structure Band (e : ℕ) (V : Plane K) : Prop where
  upper : Bound (dir 1 4) V (↑(4*(5-e):ℕ))
  right : Bound (dir 1 (-1)) V e

structure Quartic (V R U : Plane K) (J L N a b c : K) : Prop where
  v : Band 1 V
  r : Band 2 R
  u : Band 3 U
  first : entry V 0 4 = 1
  second : entry V 4 3 = -1
  nn : N ≠ 0
  bn : b ≠ 0
  eqn : 2*V*jac V U - 3*R*jac V R + jac R U = 2*rhs J L N a b c

theorem quartic (h : Scaled 1 4 3 P Q J L N a b c) :
    ∃ V R U : Plane K, Quartic V R U J L N a b c := by
  obtain ⟨P,Q,hh,hj⟩ := reduce h
  obtain ⟨V,hm,hv,ht,_,hd,hs⟩ := hh.root
  have hu := hh.short hv ht hd
  refine ⟨V,P-V^2,tangent V P Q,⟨hv,hs⟩,
    ⟨weight_back (w := 32) (hh.pu.sub (hv.pow 2)) hd,hh.pr.sub (hs.pow 2)⟩,
    ⟨hu,tangent_bound hs hh.pr hh.qr⟩,?_,?_,h.nn,h.bn,?_⟩
  · rw [← slice_coeff,hm.top,Polynomial.coeff_one,ite_eq_left rfl]
  · have he := congrArg (fun p => Polynomial.coeff p 3) ht
    change (border (rev 16 V)).coeff 3 = _ at he
    rw [border_coeff,← entry,rev,hv.reindex_entry (i := 4) (by decide)] at he
    rw [he]
    change (lead K).coeff 3 = -1
    rw [show lead K = Polynomial.X^4-Polynomial.X^3 by unfold lead; ring]
    simp [Polynomial.coeff_X_pow]
  rw [← expansion_jac,hj]

end J2.SevenReturn
