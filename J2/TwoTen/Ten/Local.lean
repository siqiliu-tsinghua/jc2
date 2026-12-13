module

public import J2.TwoTen.Ten.Angle
public import J2.TwoTen.Ten.Split
public import J2.Residue.Multiplier
public import J2.Residue.Two

/-! # The linear moment distinguishes the two conjugate centers -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open Polynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {a z b v w : K}

theorem compare {A B R S : Polynomial K} (hb : B.natDegree = 25)
    (hn : B.coeff 25 ≠ 0) (hr : R.degree < 25) (hs : S.degree < 25)
    (hr₀ : R.coeff 24 = v*B.coeff 25) (hs₀ : S.coeff 24 = w*B.coeff 25)
    (hd : B ∣ A^2-R) (hd' : B ∣ C a*A^2-S) : w = a*v := by
  have hh : B ∣ S-C a*R := by
    convert dvd_sub (dvd_mul_of_dvd_right hd (C a)) hd' using 1
    ring
  have he : S = C a*R := by
    by_contra h
    have hl := natDegree_le_of_dvd hh (sub_ne_zero.mpr h)
    have h₁ : S.natDegree ≤ 24 := by
      by_cases ht : S = 0
      · simp [ht]
      exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt ht).mpr hs)
    have h₂ : R.natDegree ≤ 24 := by
      by_cases ht : R = 0
      · simp [ht]
      exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt ht).mpr hr)
    have h₃ := hl.trans ((natDegree_sub_le _ _).trans (max_le h₁
      (natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact h₂))))
    omega
  apply mul_right_cancel₀ hn
  rw [← hs₀,he,coeff_C_mul,hr₀,mul_assoc]

variable [CharZero K]

theorem Stage.form (h : Stage P Q z b) (hz : z ≠ 0) (ha : a = b ∨ a = -b) :
    ∃ u L : K, u ≠ 0 ∧ L ≠ 0 ∧ EndForm 3 5 5 3
      (initialCol (center a (left P)) 1 3 15) (initialCol (center a (right Q)) 1 3 25) u L := by
  have hf : pair z b = (X-C a)^5*(C (z^2)*(X+C a)^5) := by
    rcases ha with rfl|rfl <;> simp only [pair,map_neg,sub_neg_eq_add] <;> ring
  have hg : (C (z^2)*(X+C a)^5).eval a ≠ 0 := by
    have hn : a ≠ 0 := ha.elim (fun e => e ▸ h.nz) (fun e => e ▸ neg_ne_zero.mpr h.nz)
    rw [eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_C,← two_mul]
    exact mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ (mul_ne_zero (by norm_num) hn))
  obtain ⟨J,hJ,hj⟩ := (h.child a ha).equation
  refine ⟨_,_,hg,?_,(h.term a ha).endForm (h.child a ha) Shifts.refl h.first h.second
    hj hf (d := 1) rfl (by decide) rfl⟩
  norm_num [hJ]

theorem Stage.local_moment (h : Stage P Q z b) (hz : z ≠ 0) (ha : a = b ∨ a = -b)
    (hv : Value (center a (right Q)) (center a (left P^2)) 25 40 2 v)
    (hw : Value (center a (right Q)) (center a (y K*left P^2)) 25 40 2 w) :
    v ≠ 0 ∧ w = a*v := by
  obtain ⟨u,L,hu,hL,hh⟩ := h.form hz ha
  have t := h.term a ha
  rw [map_pow] at hv
  have h₂ : Bound (inward (↑(1:ℕ)) (↑(3:ℕ))) ((center a (left P))^2)
      (-((↑(1:ℕ):ℤ)*↑(30:ℕ))) := (t.first.pow 2).mono (by decide)
  have he : initialCol ((center a (left P))^2) 1 3 30 =
      (initialCol (center a (left P)) 1 3 15)^2 :=
    (congrArg border (t.first.reindex_pow 1 2)).trans (map_pow _ _ _)
  obtain ⟨R,hr,hr',hR⟩ := hv.leading (by decide) t.ap t.bp t.second h₂ rfl (by decide) hh.db
  rw [he] at hR
  have hc : Carry (center a (right Q)) (center a (left P^2)) (center a (right Q))
      ((center a (left P))^2) 0 0 := by
    intro G m N i v _ hh'
    simpa using hh'
  obtain ⟨S,hs,hs',hS⟩ := hc.leading hw (by decide) t.ap t.bp t.second h₂ (d := 0)
    (W := MvPolynomial.C a+x K*y K) (by simp [test,zoom]) rfl (by decide) hh.db
  rw [he,map_add,map_mul,border_C,border_x,zero_mul,add_zero] at hS
  refine ⟨fun hz => Angle.pole hh hu hL hr (by rw [hr',hz,zero_mul]) hR,?_⟩
  exact compare hh.db (hh.leadB.trans_ne (pow_ne_zero _ hu)) hr hs hr' hs' hR hS

theorem Stage.distinguish (h : Stage P Q z b) (hz : z ≠ 0)
    (hv : AtIndex (right Q) (left P^2) (25+25) 40 2 0)
    (hw : AtIndex (right Q) (y K*left P^2) (25+25) 40 2 w) :
    w ≠ 0 := by
  have hb : b ≠ -b := fun he => h.nz (by linear_combination he/2)
  have he : border (right Q) = C ((z^2)^5)*((X-C b)^25*(X-C (-b))^25) := by
    rw [h.second,pair,mul_pow (C (z^2)),← pow_mul,mul_pow,← map_pow,map_neg,sub_neg_eq_add]
  have ht := pow_ne_zero 5 (pow_ne_zero 2 hz)
  obtain ⟨p,q,hp,hq,he₁⟩ := hv.split (by decide) (by decide) (by decide) ht hb he
  obtain ⟨r,s,hr,hs,he₂⟩ := hw.split (by decide) (by decide) (by decide) ht hb he
  obtain ⟨hn,h₁⟩ := h.local_moment hz (.inl rfl) hp hr
  obtain ⟨_,h₂⟩ := h.local_moment hz (.inr rfl) hq hs
  intro h₀
  apply mul_ne_zero h.nz hn
  linear_combination (h₀-he₂-h₁-h₂-b*he₁)/2

omit [CharZero K] in
theorem Stage.even (h : Stage P Q z b) (hv : Value Q (P^2) 50 100 7 v) :
    AtIndex (right Q) (left P^2) (25+25) 40 2 0 := by
  obtain ⟨B,T,hT,he,_⟩ := hv
  have hw := hT.zoom (by decide) he h.tie.ap h.tie.bp h.tie.second
    (l := 60+40) (by decide)
  have hx : zoom 1 2 P = x K^30*left P :=
    zoom_eq (m := 30) h.tie.first
  rw [map_pow,hx,mul_pow,← pow_mul] at hw
  obtain ⟨S,hw',hs⟩ := hw.unpad (n := 60) (N := 40)
  refine ⟨_,_,hw',?_⟩
  rw [← entry_pad S 2 (25+25-1) 60,← hs]
  exact entry_zoom_zero _ (by decide) (by decide)

omit [CharZero K] in
theorem Stage.weighted (h : Stage P Q z b) (hw : Value Q (y K*P^2) 50 100 7 w) :
    AtIndex (right Q) (y K*left P^2) (25+25) 40 2 w := by
  obtain ⟨B,T,hT,he,ht⟩ := hw
  have hv := hT.zoom (by decide) he h.tie.ap h.tie.bp h.tie.second
    (l := 61+40) (by decide)
  have hx : zoom 1 2 P = x K^30*left P := zoom_eq (m := 30) h.tie.first
  have hy : zoom 1 2 (y K) = x K*y K := by simp [zoom]
  rw [map_mul,map_pow,hx,hy,show x K*y K*(x K^30*left P)^2 = x K^61*(y K*left P^2) by ring] at hv
  obtain ⟨S,hv',hs⟩ := hv.unpad
  refine ⟨_,_,hv',?_⟩
  rw [← entry_pad S 2 (25+25-1) 61,← hs]
  exact (entry_zoom 1 (by decide : 0 < 2) T 7 49).trans ht

omit [CharZero K] in
theorem monic_right {R : Plane K} {J : K} (g : Input P Q R z J) : MonicY Q 60 :=
  ⟨g.table.second.axis_of_level (by decide : 0 < (4:ℤ)),
    Double.monic_slice (γ := 4) (n := 5) (m := 12) (P := Q) (by rw [Level,dir_one]; exact g.table.second)
      g.second g.monic g.degree⟩

variable [IsAlgClosed K] {R T G : Plane K} {J : K}

theorem isolate (g : Input P Q R z J) (hz : z ≠ 0)
    (h : Piece Q (G*P^2) Q T 60 100) :
    Value Q (G*P^2) 50 100 7 (entry T 7 59) := by
  have he : border Q = C (1:K)*((X-C 0)^50*(X-C (-z))^10) := by
    rw [g.second,map_one,one_mul,map_zero,sub_zero,map_neg,sub_neg_eq_add,mul_pow,← pow_mul,← pow_mul]
  have hv : AtIndex Q (G*P^2) (50+10) 100 7 (entry T 7 59) := ⟨Q,T,h,rfl⟩
  have hj : PowerSource Q (G*P^2) 30 36 2 := ⟨P,18,2,dvd_mul_left _ _,rfl,g.source.swap⟩
  have hh := hv.only (by decide) (by decide) (by decide) one_ne_zero
    (Ne.symm (neg_ne_zero.mpr hz)) he hj (by decide) (by decide)
  have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
  rwa [hc,AlgHom.id_apply,AlgHom.id_apply] at hh

theorem moment (g : Input P Q R z J) (hz : z ≠ 0)
    (h : Piece Q (y K*P^2) Q T 60 100) : entry T 7 59 ≠ 0 := by
  obtain ⟨b,hs⟩ := stage g hz
  obtain ⟨W,hw⟩ := table (n := 72) (monic_right g) (by decide) (by decide : 0 < 4)
    g.table.second ((g.table.first.pow 2).mono (by decide))
  have hh := isolate (G := 1) (T := W) g hz (by rw [one_mul]; exact hw.forward _)
  rw [one_mul] at hh
  exact hs.distinguish hz (hs.even hh) (hs.weighted (isolate g hz h))

end J2.TwoTen.Ten
