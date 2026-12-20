module

public import J2.Check.Lanes.Mask

/-! # 有限特征下一元商中的整字运算

每个系数占 64 位。乘法后猜测商与余式，再对原乘积、模多项式的倍数和余式
合起来做一次逐位整除检验。这样只需要验证系数上界和检验式，无需假设
预存的倒数正确，也无需把每次乘法的商和余式作为证书写入文件。
-/

@[expose] public section
namespace J2.Check.Lanes.Quotient
open Packed

variable {K : Type*} [Field K] {x a b : K} {w u v n : ℕ}

def stripe31 (n : ℕ) := stripe n * 31
def small (n w : ℕ) := (w &&& stripe31 n) == w

theorem stripe31_succ (n : ℕ) : stripe31 (n+1) = 31 + base*stripe31 n := by
  have he : base^(n+1) = (1+base*stripe n)*(base-1)+1 := by
    rw [pow_succ',← stripe_equation n,add_mul,one_mul,mul_assoc,mul_add,mul_one]
    have hb : 1 ≤ base := by decide
    omega
  rw [stripe31,stripe31,stripe,he,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide : 0 < base-1),
    add_mul,one_mul,mul_assoc]

theorem of_small (x : K) (h : small n w = true) :
    ∃ a : K, ∃ s ≤ n*31, Encodes x (w,s) a := by
  rw [small,beq_iff_eq] at h
  induction n generalizing w with
  | zero =>
    have hw : w = 0 := by simpa [stripe31,stripe] using h.symm
    subst w
    exact ⟨_,0,by simp,constant x 0⟩
  | succ n ih =>
    have hs : w % base ≤ 31 := by
      have hh := congrArg (· % base) h
      rw [show (w &&& stripe31 (n+1)) % base = (w%base &&& (stripe31 (n+1)%base)) from
        Nat.and_mod_two_pow (n := 64),stripe31_succ,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by decide : 31 < base)] at hh
      rw [← hh]
      exact Nat.and_le_right
    have ht : small n (w/base) = true := by
      have hh := congrArg (· >>> 64) h
      rw [Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
        ← show base = 2^64 from rfl,stripe31_succ,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by decide : 31 < base),zero_add] at hh
      exact beq_iff_eq.mpr hh
    obtain ⟨a,s,hb,he⟩ := ih (show (w/base &&& stripe31 n) = w/base from beq_iff_eq.mp ht)
    have hh := (constant x (w%base)).add ((variable_word x).mul he)
    simp only [lit,plus,prod,indet,Nat.mod_add_div,one_mul] at hh
    exact ⟨_,_,by omega,hh⟩

def Has (x : K) (w : ℕ) (a : K) : Prop := ∃ s ≤ 262144, Encodes x (w,s) a

theorem has_small (x : K) (hn : n ≤ 8192) (h : small n w = true) : ∃ a, Has x w a := by
  obtain ⟨a,s,hb,he⟩ := of_small x h
  exact ⟨a,s,by omega,he⟩

theorem Has.zero (h : Has x 0 a) : a = 0 := by
  obtain ⟨s,_,f,hf,_,rfl⟩ := h
  rw [base_zero f hf,Polynomial.eval₂_zero]

theorem Has.one (x : K) : Has x 1 1 := by
  exact ⟨1,by decide,by simpa [lit] using constant x 1⟩

theorem Has.indet (x : K) : Has x base x := ⟨1,by decide,variable_word x⟩

variable [CharP K 29]

theorem Has.lit (x : K) (k : ℕ) : Has x (k%29) k := by
  have hv : ((k%29:ℕ):K) = k := by
    have hh := congrArg (fun n : ℕ => (n:K)) (Nat.mod_add_div k 29)
    simpa only [Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero K 29,zero_mul,add_zero] using hh
  exact ⟨k%29, (Nat.mod_lt _ (by decide : 0 < 29)).le.trans (by decide), hv ▸ constant x (k%29)⟩

theorem checked {s q r m : ℕ} {y : K} (hs : s ≤ 68719476736)
    (hw : Encodes x (w,s) a) (hf : Has x m 0) (hq : Has x q b) (hr : Has x r y)
    (hc : fast 29 n (w+q*m+28*r) = true) : y = a := by
  obtain ⟨t,ht,he⟩ := hq
  obtain ⟨l,hl,hg⟩ := hf
  obtain ⟨i,hi,hk⟩ := hr
  obtain ⟨f,h₁,h₂,h₃⟩ := (hw.add (he.mul hg)).add ((constant x 28).mul hk)
  have hd : f.eval 1 < base := by
    change f.eval 1 = s+t*l+28*i at h₂
    have := Nat.mul_le_mul ht hl
    rw [h₂]
    unfold base
    omega
  have hh := fast_ok (by decide) hc
  change f.eval base = w+q*m+28*r at h₁
  rw [← h₁] at hh
  have hz := eval_zero x f hd hh
  rw [h₃] at hz
  have hp := CharP.cast_eq_zero K 29
  norm_num at hp hz
  linear_combination y*hp - hz

/-- The reciprocal is only a hint. A wrong hint can make the check fail. -/
structure Plan where
  n : ℕ
  modulus : ℕ
  reciprocal : ℕ

structure Sound (c : Plan) (x : K) : Prop where
  bound : c.n ≤ 8192
  root : Has x c.modulus 0

structure Elem (c : Plan) where
  data : ℕ
  valid : Bool

variable {c : Plan} {u v : Elem c}

def Rep (x : K) (u : Elem c) (a : K) := u.valid = true → Has x u.data a

def digits (n w : ℕ) : ℕ :=
  let q := ((w*148102321) >>> 32) &&& (stripe n * (2^28-1))
  w - 29*q

def Plan.finish (c : Plan) (ok : Bool) (q w : ℕ) : Elem c :=
  let s := w+q*c.modulus
  let r := digits c.n s &&& (base^c.n-1)
  ⟨r,ok && small c.n q && small c.n r && fast 29 (2*c.n+1) (s+28*r)⟩

def Plan.estimate (c : Plan) (w : ℕ) : ℕ :=
  let hi := digits c.n (w >>> (64*c.n))
  digits c.n ((hi*c.reciprocal) >>> (64*(c.n-1)))

def Elem.input (c : Plan) (w : ℕ) : Elem c := ⟨w,small c.n w⟩
def Elem.const (c : Plan) (i : ℕ) : Elem c := ⟨i%29,true⟩
def Elem.X (c : Plan) : Elem c := ⟨base,true⟩

instance (i : ℕ) : OfNat (Elem c) i := ⟨Elem.const c i⟩
instance : NatCast (Elem c) := ⟨Elem.const c⟩
instance : Add (Elem c) := ⟨fun u v => c.finish (u.valid && v.valid) 0 (u.data+v.data)⟩
instance : Sub (Elem c) := ⟨fun u v => c.finish (u.valid && v.valid) 0 (u.data+28*v.data)⟩
instance : Neg (Elem c) := ⟨fun u => 0-u⟩
instance : Mul (Elem c) := ⟨fun u v =>
  let w := u.data*v.data
  c.finish (u.valid && v.valid) (c.estimate w) w⟩

def Elem.power (u : Elem c) : ℕ → Elem c
  | 0 => 1
  | 1 => u
  | n+2 => power u (n+1)*u

instance : Pow (Elem c) ℕ := ⟨Elem.power⟩

def Elem.vanish (u : Elem c) : Bool := u.valid && u.data == 0

def Elem.unit (u : Elem c) (v : ℕ) : Bool := (u * Elem.input c v - 1).vanish

theorem Sound.finish (h : Sound c x) {ok : Bool} {q : ℕ}
    (he : ok = true → ∃ s ≤ 68719476736, Encodes x (w,s) a) :
    Rep x (c.finish ok q w) a := by
  intro hv
  simp only [Plan.finish,Bool.and_eq_true] at hv
  obtain ⟨s,hs,hw⟩ := he hv.1.1.1
  obtain ⟨_,hq⟩ := has_small x h.bound hv.1.1.2
  obtain ⟨r,hr⟩ := has_small x h.bound hv.1.2
  rw [← checked hs hw h.root hq hr hv.2]
  exact hr

theorem Rep.add (hu : Rep x u a) (hv : Rep x v b) (h : Sound c x) :
    Rep x (u+v) (a+b) := by
  apply h.finish
  intro hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hm,hn⟩ := hok
  obtain ⟨m,hm,ha⟩ := hu hm
  obtain ⟨n,hn,hb⟩ := hv hn
  exact ⟨m+n,by omega,ha.add hb⟩

theorem Rep.mul (hu : Rep x u a) (hv : Rep x v b) (h : Sound c x) :
    Rep x (u*v) (a*b) := by
  apply h.finish
  intro hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hm,hn⟩ := hok
  obtain ⟨m,hm,ha⟩ := hu hm
  obtain ⟨n,hn,hb⟩ := hv hn
  exact ⟨m*n,Nat.mul_le_mul hm hn,ha.mul hb⟩

theorem Rep.sub (hu : Rep x u a) (hv : Rep x v b) (h : Sound c x) :
    Rep x (u-v) (a-b) := by
  apply h.finish
  intro hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hm,hn⟩ := hok
  obtain ⟨m,hm,ha⟩ := hu hm
  obtain ⟨n,hn,hb⟩ := hv hn
  have hp := CharP.cast_eq_zero K 29
  have he : a-b = a+(↑(28:ℕ):K)*b := by
    norm_num at hp ⊢
    linear_combination -b*hp
  rw [he]
  exact ⟨m+28*n,by omega,ha.add ((constant x 28).mul hb)⟩

theorem Rep.nat (x : K) (i : ℕ) : Rep x (i : Elem c) i := fun _ => Has.lit x i

theorem Rep.num (x : K) (i : ℕ) : Rep x (OfNat.ofNat i : Elem c) (i:K) :=
  fun _ => Has.lit x i

theorem Rep.zero (x : K) : Rep x (0 : Elem c) 0 := by simpa using! Rep.nat (c := c) x 0
theorem Rep.one (x : K) : Rep x (1 : Elem c) 1 := by simpa using! Rep.nat (c := c) x 1

omit [CharP K 29] in
theorem Rep.X (x : K) : Rep x (Elem.X c) x := fun _ => Has.indet x

theorem Rep.neg (hu : Rep x u a) (h : Sound c x) : Rep x (-u) (-a) := by
  simpa only [zero_sub] using! (Rep.zero x).sub hu h

theorem Rep.pow (hu : Rep x u a) (n : ℕ) (h : Sound c x) : Rep x (u^n) (a^n) := by
  change Rep x (Elem.power u n) (a^n)
  induction n with
  | zero => rw [pow_zero]; exact Rep.one _
  | succ n ih =>
    cases n with
    | zero => rw [pow_one]; exact hu
    | succ n => rw [pow_succ]; exact ih.mul hu h

omit [CharP K 29] in
theorem Rep.vanish (hu : Rep x u a) (he : u.vanish = true) : a = 0 := by
  rw [Elem.vanish,Bool.and_eq_true,beq_iff_eq] at he
  exact Has.zero (he.2 ▸ hu he.1)

omit [CharP K 29] in
theorem Sound.input (h : Sound c x) (w : ℕ) : ∃ a, Rep x (Elem.input c w) a := by
  by_cases hw : small c.n w = true
  · obtain ⟨a,ha⟩ := has_small x h.bound hw
    exact ⟨a,fun _ => ha⟩
  · exact ⟨0,fun he => False.elim (hw he)⟩

theorem Rep.unit (hu : Rep x u a) (h : Sound c x) (he : u.unit w = true) : a ≠ 0 := by
  obtain ⟨v,hv⟩ := h.input w
  have hh := ((hu.mul hv h).sub (Rep.one x) h).vanish he
  intro ha
  simp [ha] at hh

end J2.Check.Lanes.Quotient
