module

public import J2.TwoForty.Triple.Contact
public import J2.Residue.SimplePole
public import J2.Residue.Prepare

/-! # Determining the boundary coefficient from the thirtieth residue -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q G L R S : Plane K} {t a v c d e J z α β : K}
    {f : Polynomial K}

theorem view_slope (hw : view z α β G = x K^7*L)
    (hl : border L = Polynomial.C t*Polynomial.X) : (border G).coeff 1 = t := by
  have hd (P : Plane K) : pderiv 1 (view z α β P) = view z α β (pderiv 1 P)*x K^7 := by
    have he : view z α β =
        subst (x K^2) (x K^2*(C z+C α*x K^2+C β*x K^4+x K^5*y K)) := by
      ext i : 1
      fin_cases i
      · exact (view_x z α β).trans (subst_x ..).symm
      exact (view_y z α β).trans (subst_y ..).symm
    rw [he,pderiv_subst]
    simp [x,y]
    left
    ring
  have h₁ := hd G
  rw [hw] at h₁
  have h₂ : pderiv 1 L = view z α β (pderiv 1 G) := by
    apply mul_right_cancel₀ (pow_ne_zero 7 (X_ne_zero 0 : x K ≠ 0))
    simpa [x,mul_comm] using h₁
  have h₃ := congrArg (fun T => (border T).eval (0:K)) h₂
  change (border (pderiv 1 L)).eval 0 = (border (view z α β (pderiv 1 G))).eval 0 at h₃
  rw [view_at,border_dy,border_dy,hl,Polynomial.derivative_C_mul,Polynomial.derivative_X,
    mul_one,Polynomial.eval_C,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative] at h₃
  norm_num at h₃
  exact h₃.symm

theorem Frame.thirty [CharZero K] (h : Frame P Q a J f) (t₀ : Test G a)
    (hf : Fractions P Q G R S c d e) (hu : t ≠ 0) (ht : (border G).coeff 1 = t) :
    ∃ v, Value (P^2) (G*Q^2) 24 512 30 v ∧ t*v = e := by
  have hm : (border (P^2)).Monic := (h.monicY.pow 2).border_monic
  obtain ⟨B,D,hb,hB⟩ := prepared hm (h.monicY.pow 2).border_degree (by decide)
    (by decide : 0 < 512) (G*Q^2)
  have he : border B = base a^24 := by rw [hB,map_pow,h.left.first,← pow_mul]
  obtain ⟨_,_,_,v,_,_,_,_,_,_,hv,_⟩ := hb.at_root (m := 3) (r := 24) he (base_monic a) (base_degree a)
    (at_zero h.nz) (by decide) (by decide) (by decide) (by decide : 30 < 512)
  have hw : Value (P^2) (G*Q^2) 24 512 30 v := by simpa [center,subst_id] using hv
  refine ⟨v,hw,?_⟩
  rw [← ht]
  apply Value.simple (m := 23) hw (by decide) (H := G*S+C d*x K^27)
    (by rw [t₀.first,Polynomial.coeff_zero_eq_eval_zero];simp [base]) (ht.trans_ne hu)
  apply dvd_trans (pow_dvd_pow (x K) (by decide : 31 ≤ 36))
  convert hf.square using 1
  ring

theorem Point.thirty [CharZero K] [IsAlgClosed K] (h : Point P Q J f z α β)
    (hv : Value (P^2) (G*Q^2) 24 512 30 v)
    (hg : x K ∣ zoom 1 1 G) (hw : view z α β G = x K^7*L) :
    let A := border (corner z α β 12 9 P)
    let B := border (corner z α β 16 12 Q)
    ∃ T : Polynomial K, T.degree < 18 ∧ T.coeff 17 = v*(A^2).coeff 18 ∧
      A^2 ∣ border L*B^2-T := by
  obtain ⟨W,hw'⟩ := (show x K^1 ∣ zoom 1 1 G by simpa using hg)
  have ht := h.read (p := 2) (by decide) (by decide) (by decide)
    hv hw' (j := 20) rfl (by decide)
  have hx := ht.zoom_to (by decide) h.tie.ap h.tie.bp
    (h.tie.first.inward_power 2) (h.weight hw' (d := 5) hw 2) (M := 1) (j := 0) rfl (by decide)
  have hA : Cluster.focus 5 2 (2*9) ((stage z α β 12 P)^2) = (corner z α β 12 9 P)^2 := by
    rw [Cluster.focus,Nat.cast_mul,show -((↑(5:ℕ):ℤ)*(↑(2:ℕ)*↑(9:ℕ))) =
      (↑(2:ℕ):ℤ)*(-(↑(5:ℕ)*↑(9:ℕ))) by ring,h.tie.first.reindex_pow]
    rfl
  rw [hA] at hx
  obtain ⟨_,w⟩ := h.form
  have hh := hx.read_zero (by decide) (by decide)
    (by rw [map_pow,Polynomial.natDegree_pow,w.da])
  simp only [map_pow,map_mul] at hh
  exact hh

open Polynomial in
theorem boundary {A B T U : Polynomial K} (ha : A.natDegree = 18)
    (hd : T.degree < 18) (hv : T.coeff 17 = v*A.coeff 18) (ht : t ≠ 0)
    (hm : A ∣ Polynomial.C t*Polynomial.X*B-T) (he : t*v = e)
    (hb : ((Polynomial.C t*Polynomial.X)^2*B-A*((Polynomial.C t*Polynomial.X)^2*U+
        Polynomial.C e)).natDegree ≤ 18) :
    ((Polynomial.C t*Polynomial.X)^2*B-A*((Polynomial.C t*Polynomial.X)^2*U+
        Polynomial.C e)).coeff 18 = 0 := by
  let L := Polynomial.C t*Polynomial.X
  let W := L*B-A*(L*U)
  have hw : W.natDegree ≤ 17 := by
    by_cases hn : W = 0
    · simp [hn]
    have h₁ : (L*W).natDegree ≤ 18 := by
      rw [show L*W = L^2*B-A*(L^2*U+Polynomial.C e)+Polynomial.C e*A by unfold W;ring]
      exact (natDegree_add_le ..).trans (max_le hb ((natDegree_C_mul_le ..).trans_eq ha))
    rw [show L = _ from rfl,mul_assoc,natDegree_C_mul ht,natDegree_X_mul hn] at h₁
    omega
  have hw' : A ∣ W-T := by
    rw [show W-T = L*B-T-A*(L*U) by unfold W;ring]
    exact dvd_sub hm (dvd_mul_right _ _)
  have heq : W = T := by
    apply sub_eq_zero.mp
    apply eq_zero_of_dvd_of_natDegree_lt hw'
    have ht' : T.natDegree < 18 := by
      by_cases hn : T = 0
      · simp [hn]
      exact (natDegree_lt_iff_degree_lt hn).mpr hd
    exact (natDegree_sub_le W T).trans_lt (by omega)
  rw [show L^2*B-A*(L^2*U+Polynomial.C e) = L*T-Polynomial.C e*A by
        rw [← heq];unfold W;ring,show L = _ from rfl,mul_assoc,Polynomial.coeff_sub,
      Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,Polynomial.coeff_X_mul T 17,hv,← he]
  ring

def Sharp (E F L U : Plane K) (e : K) : Prop :=
  ((border L)^2*(border F)^2-(border E)^2*((border L)^2*border U+
    Polynomial.C e)).coeff 18 = 0

theorem Frame.sharp [CharZero K] [IsAlgClosed K] {g : Polynomial K} {U V : Plane K}
    (h : Frame P Q a J f) (t₀ : Test G a) (hf : Fractions P Q G R S c d e)
    (ho : Point P Q J g z α β) (hg : x K ∣ zoom 1 1 G)
    (hw : view z α β G = x K^7*L) (hl : border L = Polynomial.C t*Polynomial.X) (ht : t ≠ 0)
    (hs : Scaled (corner z α β 12 9 P) (corner z α β 16 12 Q) L U V c d e) :
    Sharp (corner z α β 12 9 P) (corner z α β 16 12 Q) L V e := by
  obtain ⟨v,hv,he⟩ := h.thirty t₀ hf ht (view_slope hw hl)
  obtain ⟨T,hd,hc,hm⟩ := ho.thirty hv hg hw
  obtain ⟨_,w⟩ := ho.form
  rw [hl] at hm
  rw [Sharp,hl]
  apply boundary (by rw [Polynomial.natDegree_pow,w.da]) hd hc ht hm he
  have hb := hs.square.coeffX_le (by decide) (by decide : (126:ℤ) <
    ↑(0:ℕ)*(-1)+(↑(18:ℕ)+1)*7)
  simp only [coeffX_zero,map_mul,map_pow,map_sub,map_add,border_C,border_x,mul_zero,add_zero,
    hl] at hb
  convert hb using 2
  ring

end J2.TwoForty.First
