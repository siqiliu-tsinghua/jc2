module

public import J2.TwinTwelve.Corner
public import J2.HundredEight.FourTerminal
public import J2.Residue.Slope

/-! # Pulling back the sevenfold and elevenfold orbits to the finite table -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open MvPolynomial Residue Cover OneForty TwoRoots Sixfold Sixfold.Last Cluster

variable {K : Type*} [Field K] {P Q H F G S U V L : Plane K} {a b c d u t r z J : K}
    {f : Polynomial K} {m n e k i j R : ℕ}

variable {A p q l D E : ℕ} [CharZero K]

abbrev satellite (A n e : ℕ) (P : Plane K) :=
  centerFace (inward A n) (-((A:ℤ)*(e*12 : ℕ))) 1 0 P

omit [CharZero K] in
theorem LateOrbit.inner (o : LateOrbit A n p q l k D E)
    (hp : Bound (inward A n) P (-((A:ℤ)*(e*12:ℕ))))
    (hc : Bound (inward (↑(5:ℕ)) (↑(2:ℕ))) (satellite A n e P) (-((↑(5:ℕ):ℤ)*(e*k:ℕ)))) :
    Bound (inward (↑(5:ℕ)) (↑(2:ℕ))) P (-(↑(55*e:ℕ):ℤ)) := by
  have he : zoom A n P = x K^(A*(e*12))*satellite A n e P := by
    rw [← Nat.cast_mul] at hp
    rw [zoom_eq hp]
    simp [satellite,centerFace]
  have hh := Sixfold.combine he hc (by cases o <;> decide) (by decide)
  intro d hd
  have ht := hh _ hd
  rw [wt_inward] at ht ⊢
  cases o <;> omega

theorem LateOrbit.scan (o : LateOrbit A n p q l k D E)
    (h : Cyclic P 2 (28*e)) (ha : a ≠ 0)
    (hp : Bound (inward A n) (near a t u P) (-((A:ℤ)*(e*12:ℕ))))
    (hc : Bound (inward (↑(5:ℕ)) (↑(2:ℕ))) (satellite A n e (near a t u P))
      (-((↑(5:ℕ):ℤ)*(e*k:ℕ)))) :
    Bound (axis 0) (sectionAt a t u (28*e) P) (↑(4*e:ℕ)) ∧
    Bound (dir 2 (-1)) (sectionAt a t u (28*e) P) e ∧
    Read (sectionAt a t u (28*e) P) (satellite A n e (near a t u P)) n p (q*(4*e)) a := by
  have hl := o.inner hp hc
  have hw := weaken hp (by cases o <;> decide) (u := 2) (v := 1) (by cases o <;> decide)
  rw [← Nat.cast_mul] at hw
  have h₀ := read_cover h ha (by decide : 0 < 1*2) (n := 4*e)
    (m := 2*(e*12)) (by omega) (zoom_eq hw)
  have h₁ := read_cover h ha (by decide : 1 < 2*2) (n := e) (m := 55*e)
    (by omega) (zoom_eq hl)
  refine ⟨cap h₀,h₁.bound,read_cover h ha (by cases o <;> decide)
    (m := A*(e*12)) (by cases o <;> omega) ?_⟩
  rw [show n*2+p = A by cases o <;> decide]
  rw [← Nat.cast_mul] at hp
  rw [zoom_eq hp]
  simp [satellite,centerFace]

theorem LateOrbit.ends (o : LateOrbit A n p q l k D E)
    (h : Read P S n p (q*(4*e)) a) (ha : a ≠ 0)
    (hS : Starts S (e*k)) (hd : (border S).natDegree = e*12)
    (hr : Regular (4*e) t c d P) (hs : Bound (dir 2 (-1)) P e) :
    ∃ z : K, z ≠ 0 ∧ TableEnd p q l e (C z*readBack t c d (4*e) P) := by
  have hh : (n:ℤ)-3*p = q := by cases o <;> decide
  have hw : 3*(p:ℤ) < n := by cases o <;> decide
  have hu := hr.side h.bound (by omega) (by omega)
  rw [hh] at hu
  have ht : entry (readBack t c d (4*e) P) 0 (4*e) ≠ 0 := by
    have hb : wt (dir n (-(p:ℤ))) (idx (4*e) (e*12)) = ↑(q*(4*e):ℕ) := by
      rw [wt_dir,idx_left,idx_right]; cases o <;> omega
    rw [hr.corner h.bound (by omega) hw hb (by omega),Ne,h.entry_iff ha hb]
    intro hz
    exact Polynomial.leadingCoeff_ne_zero.mpr hS.1 (by rw [← Polynomial.coeff_natDegree,hd,hz])
  obtain ⟨v,hv,hm⟩ := make_monic hr.degree hu (by cases o <;> decide) ht
  refine ⟨v,hv,hm,(hr.side hs (by decide) (by decide)).C_mul _,hu.C_mul _,?_⟩
  have hb : wt (dir n (-(p:ℤ))) (idx (l*e) (e*k)) = ↑(q*(4*e):ℕ) := by
    rw [wt_dir,idx_left,idx_right]; cases o <;> omega
  rw [entry_scale,hr.corner h.bound (by omega) hw hb (by cases o <;> omega)]
  apply mul_ne_zero hv
  rw [Ne,h.entry_iff ha hb,border_coeff]
  exact mem_support_iff.mp hS.mem

theorem LateOrbit.side (o : LateOrbit A n p q l k D E)
    (h : TwentyEightEnd.Side 7 2 (28*e) b P) (ha : a ≠ 0)
    (h₀ : Starts (near a t u P) (e*12))
    (hp : Bound (inward A n) (near a t u P) (-((A:ℤ)*(e*12:ℕ))))
    (hS : Starts (satellite A n e (near a t u P)) (e*k))
    (hc : Bound (inward (↑(5:ℕ)) (↑(2:ℕ))) (satellite A n e (near a t u P))
      (-((↑(5:ℕ):ℤ)*(e*k:ℕ)))) :
    Regular (4*e) t (-b) (tail a t u (-b) 0) (sectionAt a t u (28*e) P) ∧
    ∃ z : K, z ≠ 0 ∧ TableEnd p q l e (C z*readBack t (-b) (tail a t u (-b) 0)
      (4*e) (sectionAt a t u (28*e) P)) := by
  obtain ⟨h₁,h₂,h₃⟩ := o.scan (cyclic h) ha hp hc
  have hd := h₀.column_degree (by cases o <;> decide) (by cases o <;> decide) hp
  refine ⟨reg h h₁,o.ends h₃ ha hS ?_ (reg h h₁) h₂⟩
  simpa [satellite,centerFace] using hd

structure OrbitTable (p q l : ℕ) (P Q : Plane K) (a t u c d J : K) : Prop where
  an : a ≠ 0
  cn : c ≠ 0
  jn : J ≠ 0
  left : TableEnd p q l 2 P
  right : TableEnd p q l 3 Q
  source_eq : jac P Q = C J*source a t u c d

set_option maxHeartbeats 650000 in
theorem Frame.orbit_table [IsAlgClosed K] (h : Frame P Q f a b J)
    (o : LateOrbit A n p q l k D E) (hg : Later (center a P) (center a Q) A n D E k) :
    ∃ F G : Plane K, ∃ t u d N, OrbitTable p q l F G a t u (-b) d N := by
  obtain ⟨U,V,H,z,hz,path,c,tie,cut,g,hm,_⟩ := hg
  rw [hz (by cases o <;> decide)] at hm
  obtain ⟨t,u,hu,hv⟩ := Sixfold.quadratic path tie (by cases o <;> decide)
  rw [Sixfold.at_center] at hu hv
  subst U V
  have hs := c.child tie cut g 0 hm (by cases o <;> decide)
  have hgr := (grid_one _).zero_child tie.first
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at hgr
  have ht := o.terminal hs hgr
  obtain ⟨r₁,v,vn,pp⟩ := o.side (e := 2) h.left h.ne c.first tie.first hs.first ht.first
  obtain ⟨r₂,w,wn,qq⟩ := o.side (e := 3) h.right h.ne c.second tie.second hs.second ht.second
  refine ⟨_,_,t,u,tail a t u (-b) 0,v*w*(-J/(2:ℕ)),h.ne,neg_ne_zero.mpr h.bn,
    by simp [vn,wn,h.face.jn],pp,qq,?_⟩
  rw [jac_C_mul_left,jac_C_mul_right,read_source r₁.cap r₂.cap (section_source h t u)
    r₁.bound r₂.bound,map_mul,map_mul,mul_assoc,mul_assoc]

end J2.TwinTwelve
