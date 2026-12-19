-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
namespace Bound45
-- q is the number of nonzero symbols. Zero denotes the prescribed original
-- prefix at that location, even when the prefix varies with the index.
def Vol (q : Nat) : Nat → Nat → Nat
 | 0,_ => 1
 | n+1,r => Vol q n r + (if r=0 then 0 else q*Vol q n (r-1))
def ball (q : Nat) : Nat → Nat → List (List Nat)
 | 0,_ => [[]]
 | n+1,r =>
   (ball q n r).map (0 :: ·) ++
   if r=0 then [] else (List.range q).flatMap fun v => (ball q n (r-1)).map ((v+1) :: ·)
def weight : List Nat → Nat
 | [] => 0
 | a::l => (if a=0 then 0 else 1)+weight l

theorem flatSize {α β : Type} (l : List α) (g : α → List β)
    (k : Nat) (h : ∀ x, (g x).length=k) : (l.flatMap g).length=l.length*k := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih,h,Nat.add_mul,Nat.add_comm]

theorem volume (q n r : Nat) : (ball q n r).length=Vol q n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [ball,Vol,List.length_append,List.length_map,ih]
    split
    · simp
    · rw [flatSize _ _ (Vol q n (r-1)) (by intro x;rw [List.length_map,ih]),List.length_range]

theorem cover (q r : Nat) (l : List Nat) (alphabet : ∀ a ∈ l, a≤q) (w : weight l≤r) :
    l ∈ ball q l.length r := by
  induction l generalizing r with
  | nil => simp [ball]
  | cons a l ih =>
    have h : ∀ x ∈ l, x≤q := fun x hx => alphabet x (by simp [hx])
    rw [List.length_cons,ball,List.mem_append]
    cases a with
    | zero =>
      left;apply List.mem_map.mpr
      exact ⟨l,ih r h (by simpa [weight] using w),rfl⟩
    | succ a =>
      simp [weight] at w
      have ha := alphabet (a+1) (by simp)
      right;rw [ite_eq_right (by omega)]
      exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨l,ih (r-1) h (by omega),rfl⟩⟩


end Bound45
namespace Audit46
open Bound45
set_option maxHeartbeats 800000

theorem volMono (q n m r : Nat) (h : n ≤ m) : Vol q n r ≤ Vol q m r := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction t with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [← Nat.add_assoc, Vol];exact Nat.le_trans ih (Nat.le_add_right _ _)

-- One block of b coordinates costs one bit plus the encoding of nonzero symbols.
theorem step (q b C n X : Nat) (cap : q*(b+b) ≤ C)
    (atStart : ∀ r, Vol q n r ≤ X*C^r) (i : Nat) (hi : i ≤ b) :
    ∀ r, b*Vol q (n+i) r ≤ (b+i)*(X*C^r) := by
  induction i with
  | zero =>
    intro r
    simp only [Nat.add_zero]
    exact Nat.mul_le_mul_left _ (atStart r)
  | succ i ih =>
    have a := ih (by omega)
    intro r
    rw [← Nat.add_assoc n,Vol,Nat.mul_add,← Nat.add_assoc b,Nat.add_mul,Nat.one_mul]
    apply Nat.add_le_add (a r)
    cases r with
    | zero => simp
    | succ r =>
      simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
      rw [Nat.mul_left_comm]
      apply Nat.le_trans (Nat.mul_le_mul_left q (a r))
      rw [← Nat.mul_assoc q, Nat.mul_comm (q*(b+i)),Nat.pow_succ,← Nat.mul_assoc X]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left q (by omega)) cap)

theorem blocks (q b C g : Nat) (hb : 0<b) (hc : 0<C) (cap : q*(b+b) ≤ C) :
    ∀ r, Vol q (g*b) r ≤ 2^g*C^r := by
  induction g with
  | zero =>
    intro r
    simp only [Nat.zero_mul,Vol,Nat.pow_zero,Nat.one_mul]
    exact Nat.pow_pos hc
  | succ g ih =>
    intro r
    have a := step q b C (g*b) (2^g) cap ih b (Nat.le_refl b) r
    rw [Nat.add_mul] at a
    rw [Nat.succ_mul, Nat.pow_succ, Nat.mul_comm (2^g) 2, Nat.mul_assoc, Nat.two_mul]
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [Nat.mul_add]
    exact a
end Audit46

-- The volume recurrence and block estimate above are reused from Stage 57.
namespace Batch88
open Bound45 Audit46 Finset
noncomputable section
set_option maxHeartbeats 1800000
abbrev Bits (n : ℕ) := Fin (2^n)
abbrev Cell (h l : ℕ) := Bits h × Bits l
abbrev Pos (T D : ℕ) := Fin T ⊕ Fin D
abbrev Triple (T D l S : ℕ) := (Pos T D → Bits l) × Bits S × Bits S
abbrev Arr (T D h l : ℕ) := Pos T D → Cell h l
def zH (h : ℕ) : Bits h := ⟨0,by positivity⟩
def nz (x : ℕ) := if x = 0 then 0 else 1
def box (q n k : ℕ) := (ball q n k).toFinset

theorem weightOf {n : ℕ} (v : Fin n → ℕ) : weight (List.ofFn v) = ∑ i, nz (v i) := by
  induction n with
  | zero => simp [weight]
  | succ n ih => rw [List.ofFn_succ,weight,Fin.sum_univ_succ,ih]; rfl

variable {α : Type} [Fintype α]
def serialize (v : α → ℕ) := List.ofFn (v ∘ (Fintype.equivFin α).symm)
theorem serialInj {v w : α → ℕ} (he : serialize v = serialize w) : v = w := by
  have hh := List.ofFn_injective he
  funext i
  simpa using congrFun hh (Fintype.equivFin α i)
theorem serialMem {q k : ℕ} (v : α → ℕ) (hv : ∀ i, v i ≤ q)
    (hk : (∑ i, nz (v i)) ≤ k) : serialize v ∈ box q (Fintype.card α) k := by
  apply List.mem_toFinset.mpr
  have hn : (serialize v).length = Fintype.card α := List.length_ofFn
  rw [← hn]
  apply cover
  · intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    apply hv
  · unfold serialize
    rw [weightOf]
    simpa [Function.comp_def, Equiv.sum_comp] using
      ((Equiv.sum_comp (Fintype.equivFin α).symm (fun i => nz (v i))).trans_le hk)
theorem blockCap {n g d b k : ℕ} (hg : n ≤ g*2^d) :
    (box (2^b) n k).card ≤ 2^(g+(b+d+1)*k) := by
  have c : 2^b*(2^d+2^d) ≤ (2:ℕ)^(b+d+1) := by
    rw [Nat.pow_succ,Nat.pow_add,← Nat.mul_two,Nat.mul_assoc]
  apply le_trans (List.toFinset_card_le (l:=ball (2^b) n k))
  rw [volume,Nat.pow_add, Nat.pow_mul]
  exact (volMono _ _ _ _ hg).trans (blocks _ _ _ _ (by positivity) (by positivity) c k)

-- true = read an entire message, false = overwrite an entire message.
-- The prefix has an execution-independent physical coordinate space.
-- paid refers to the union of writes in this particular execution.
structure Batch (R : Bool) (T D h l S E r : ℕ) where
  st : Triple T D l S → Bits E
  mem : Triple T D l S → Arr T D h l
  postSt : Triple T D l S → Bits E
  post : Triple T D l S → Arr T D h l
  perm : Triple T D l S → (Pos T D ≃ Pos T D)
  paid : Triple T D l S → Pos T D → Bool
  budget : ∀ x, (∑ i, (paid x i).toNat) ≤ r
  intact : ∀ x i, paid x i = false → mem x i = (zH h,x.1 i)
  unchanged : ∀ x i, paid x i = false → post x i = mem x i
  tail : ∀ x (i : Fin D), post x (perm x (.inr i)) = mem x (perm x (.inr i))
  prior : ∀ x y, x.1 = y.1 → x.2.1 = y.2.1 → mem x = mem y
  recover : ∀ x y, st x = st y → mem x = mem y → x.1 = y.1 ∧ x.2.1 = y.2.1
  next : ∀ x y, st x = st y → x.2.2 = y.2.2 → ∀ i : Fin T,
    (∀ j : Fin T, j < i → mem x (perm x (.inl j)) = mem y (perm y (.inl j))) →
      perm x (.inl i) = perm y (.inl i)
  order : ∀ x y, st x = st y → x.2.2 = y.2.2 →
    (∀ i : Fin T, mem x (perm x (.inl i)) = mem y (perm y (.inl i))) →
      perm x = perm y
  output : R = true → ∀ x y, st x = st y → x.2.2 = y.2.2 →
    (∀ i : Fin T, mem x (perm x (.inl i)) = mem y (perm y (.inl i))) → x.2.1 = y.2.1
  written : R = false → ∀ x y, postSt x = postSt y → post x = post y → x.2.2 = y.2.2

variable {T D h l S E r : ℕ} {R : Bool} (m : Batch R T D h l S E r)

def hit (x : Triple T D l S) := ∑ i : Fin T, (m.paid x (m.perm x (.inl i))).toNat
theorem totals (x : Triple T D l S) :
    hit m x + ∑ i : Fin D, (m.paid x (m.perm x (.inr i))).toNat ≤ r := by
  have t := m.budget x
  rw [← Equiv.sum_comp (m.perm x) (fun i => (m.paid x i).toNat), Fintype.sum_sum_type] at t
  exact t

def delta (a b : Cell h l) : ℕ :=
  if a=b then 0 else (Fintype.equivFin (Cell h l) b).val+1
theorem deltaLe (a b : Cell h l) : delta a b ≤ 2^(h+l) := by
  unfold delta
  split
  · exact Nat.zero_le _
  · have hc : Fintype.card (Cell h l) = 2^(h+l) := by simp [Cell,Bits,pow_add]
    rw [← hc]
    exact (Fintype.equivFin (Cell h l) b).isLt
theorem deltaInj {a b c : Cell h l} (e : delta a b = delta a c) : b = c := by
  unfold delta at e
  split_ifs at e with u v
  · exact u.symm.trans v
  · exact (Fintype.equivFin _).injective (Fin.ext (Nat.succ.inj e))

def one (x : Triple T D l S) (i : Pos T D) :=
  if R then match i with
    | .inl j => delta (zH h,x.1 (m.perm x (.inl j))) (m.mem x (m.perm x (.inl j)))
    | .inr _ => 0
  else delta (m.mem x i) (m.post x i)
theorem oneFit (x : Triple T D l S) :
    serialize (one m x) ∈ box (2^(h+l)) (T+D) (hit m x) := by
  have hc : Fintype.card (Pos T D) = T+D := by simp [Pos]
  rw [← hc]
  apply serialMem
  · intro i
    cases i <;> simp only [one] <;> split <;> first | apply deltaLe | exact Nat.zero_le _
  · cases R with
    | true =>
      rw [Fintype.sum_sum_type]
      simp [one,nz]
      apply sum_le_sum
      intro i _
      cases hp : m.paid x (m.perm x (.inl i)) with
      | false => simp [m.intact _ _ hp,delta]
      | true => split <;> decide
    | false =>
      rw [← Equiv.sum_comp (m.perm x) (fun i => nz (one m x i)),Fintype.sum_sum_type]
      simp only [one,Bool.false_eq_true,ite_false,m.tail]
      have z : ∀ a : Cell h l, nz (delta a a) = 0 := by simp [nz,delta]
      simp only [z,sum_const_zero,add_zero]
      apply sum_le_sum
      intro i _
      cases hp : m.paid x (m.perm x (.inl i)) with
      | false => rw [m.unchanged _ _ hp,z]; rfl
      | true => unfold nz;split <;> decide



def side {R : Bool} (x : Triple T D l S) := if R then x.2.2 else x.2.1
def state (x : Triple T D l S) := if R then m.st x else m.postSt x

theorem first {x y : Triple T D l S} (hx : x.1=y.1) (hs : side (R:=R) x = side (R:=R) y)
    (he : state m x = state m y) (hc : serialize (one m x) = serialize (one m y)) : x=y := by
  have f := serialInj hc
  apply Prod.ext hx
  cases R with
  | true =>
    simp only [side,state,ite_true] at he hs
    refine Prod.ext (m.output rfl x y he hs ?_) hs
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have e := m.next x y he hs i ih
      have t := congrFun f (.inl i)
      simp only [one,ite_true,hx] at t
      rw [e] at t ⊢
      exact deltaInj t
  | false =>
    simp only [side,state,Bool.false_eq_true,ite_false] at he hs
    refine Prod.ext hs (m.written rfl x y he ?_)
    funext i
    have t := congrFun f i
    simp only [one,Bool.false_eq_true,ite_false,m.prior x y hx hs] at t
    exact deltaInj t

def front (x : Triple T D l S) (i : Fin T) :=
  if m.paid x (m.perm x (.inl i)) then (m.mem x (m.perm x (.inl i))).1.val+1 else 0
def back (x : Triple T D l S) (i : Fin D) := (m.mem x (m.perm x (.inr i))).1.val
def lows (x : Triple T D l S) (i : Pos T D) := (m.mem x (m.perm x i)).2
theorem frontFit (x : Triple T D l S) :
    serialize (front m x) ∈ box (2^h) T (hit m x) := by
  have hc : serialize (front m x) ∈ box (2^h) (Fintype.card (Fin T)) (hit m x) := by
    apply serialMem
    · intro i
      unfold front
      split
      · exact (m.mem x (m.perm x (.inl i))).1.isLt
      · exact Nat.zero_le _
    · apply sum_le_sum
      intro i _
      unfold front
      cases m.paid x (m.perm x (.inl i)) <;> simp [nz]
  simpa using hc
theorem backFit (x : Triple T D l S) :
    serialize (back m x) ∈ box (2^h) D (r-hit m x) := by
  have hc : serialize (back m x) ∈ box (2^h) (Fintype.card (Fin D)) (r-hit m x) := by
    apply serialMem
    · exact fun i => Nat.le_of_lt (m.mem x (m.perm x (.inr i))).1.isLt
    · have t := totals m x
      refine le_trans ?_ (Nat.le_sub_of_add_le (by rw [add_comm];exact t))
      apply sum_le_sum
      intro i _
      cases hp : m.paid x (m.perm x (.inr i)) with
      | false => simp [back,m.intact _ _ hp,zH,nz]
      | true => unfold nz; split <;> decide
  simpa using hc

theorem highRead (x : Triple T D l S) (i : Fin T) :
    (m.mem x (m.perm x (.inl i))).1.val = front m x i - 1 := by
  unfold front
  cases hp : m.paid x (m.perm x (.inl i)) with
  | false => simp [m.intact _ _ hp,zH]
  | true => simp

theorem second {x y : Triple T D l S} (hz : x.2.2=y.2.2) (hs : m.st x=m.st y)
    (hl : lows m x=lows m y) (hf : serialize (front m x) = serialize (front m y))
    (hb : serialize (back m x) = serialize (back m y)) : x=y := by
  have fp : ∀ i : Fin T, m.mem x (m.perm x (.inl i)) = m.mem y (m.perm y (.inl i)) := by
    intro i
    exact Prod.ext (Fin.ext (by rw [highRead,highRead,serialInj hf])) (congrFun hl (.inl i))
  have pp := m.order x y hs hz fp
  have same : m.mem x=m.mem y := by
    funext i
    obtain ⟨j,rfl⟩ := (m.perm x).surjective i
    conv => rhs; rw [pp]
    cases j with
    | inl j => exact fp j
    | inr j => exact Prod.ext (Fin.ext (congrFun (serialInj hb) j)) (congrFun hl (.inr j))
  have z := m.recover x y hs same
  exact Prod.ext z.1 (Prod.ext z.2 hz)


def bucket (j : ℕ) := univ.filter fun x => hit m x = j
def common (T D l S : ℕ) := Fintype.card (Pos T D → Bits l) * 2^S

theorem firstCount {g d j : ℕ} (hw : T+D ≤ g*2^d) :
    (bucket m j).card ≤ common T D l S * 2^E * 2^(g+(h+l+d+1)*j) := by
  let c := box (2^(h+l)) (T+D) j
  let enc : ↥(bucket m j) → (((Pos T D → Bits l) × Bits S) × Bits E) × ↥c :=
    fun x => (((x.val.1,side (R:=R) x.val),state m x.val),⟨serialize (one m x.val),by
      have q := oneFit m x.val
      rw [(mem_filter.mp x.property).2] at q
      exact q⟩)
  have inj : Function.Injective enc := by
    intro x y e
    exact Subtype.ext (first m (congrArg (fun t => t.1.1.1) e)
      (congrArg (fun t => t.1.1.2) e) (congrArg (fun t => t.1.2) e)
      (congrArg (fun t => t.2.val) e))
  have z := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_coe] at z
  exact z.trans (Nat.mul_le_mul
    (le_of_eq (by simp [Bits,common])) (blockCap hw))

theorem secondCount {g₁ g₂ u d j : ℕ} (ht : T ≤ g₁*2^u) (hd : D ≤ g₂*2^d) :
    (bucket m j).card ≤ common T D l S * 2^E *
      (2^(g₁+(h+u+1)*j) * 2^(g₂+(h+d+1)*(r-j))) := by
  let a := box (2^h) T j
  let b := box (2^h) D (r-j)
  let enc : ↥(bucket m j) → (((Pos T D → Bits l) × Bits S) × Bits E) × (↥a × ↥b) :=
    fun x => (((lows m x.val,x.val.2.2),m.st x.val),⟨serialize (front m x.val),by
      have q := frontFit m x.val
      rw [(mem_filter.mp x.property).2] at q
      exact q⟩,⟨serialize (back m x.val),by
      have q := backFit m x.val
      rw [(mem_filter.mp x.property).2] at q
      exact q⟩)
  have inj : Function.Injective enc := by
    intro x y e
    exact Subtype.ext (second m (congrArg (fun t => t.1.1.2) e)
      (congrArg (fun t => t.1.2) e) (congrArg (fun t => t.1.1.1) e)
      (congrArg (fun t => t.2.1.val) e) (congrArg (fun t => t.2.2.val) e))
  have z := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at z
  exact z.trans (Nat.mul_le_mul
    (le_of_eq (by simp [Bits,common])) (Nat.mul_le_mul (blockCap ht) (blockCap hd)))

theorem cross {a x j c : ℕ} (p : 0<a) (lim : x*j ≤ c) :
    min (a*j) (c-x*j) ≤ a*c/(a+x) := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  by_cases e : a*j ≤ c-x*j
  · rw [min_eq_left e]
    have v : (a+x)*j ≤ c := by rw [add_mul]; omega
    nlinarith only [Nat.mul_le_mul_left a v]
  · rw [min_eq_right (by omega)]
    have v : c ≤ (a+x)*j := by rw [add_mul]; omega
    have eq := Nat.sub_add_cancel lim
    nlinarith only [Nat.mul_le_mul_left x v,congrArg (fun t => t*(a+x)) eq]

theorem byHit {g₁ g₂ u d j : ℕ} (hu : u ≤ d)
    (ht : T ≤ g₁*2^u) (hd : D ≤ g₂*2^d) (hj : j ≤ r) :
    (bucket m j).card ≤ common T D l S * 2^E *
      2^(g₁+g₂+(h+l+d+1)*((h+d+1)*r)/(h+l+d+1+(d-u))) := by
  have hw : T+D ≤ (g₁+g₂)*2^d := by
    rw [add_mul]
    exact Nat.add_le_add (ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hu))) hd
  have a := firstCount (j:=j) m hw
  have b := secondCount (j:=j) m ht hd
  rw [← pow_add] at b
  have id : g₁+(h+u+1)*j+(g₂+(h+d+1)*(r-j)) + (d-u)*j = g₁+g₂+(h+d+1)*r := by
    nlinarith only [congrArg (fun t => (h+d+1)*t) (Nat.sub_add_cancel hj),
      congrArg (fun t => t*j) (Nat.sub_add_cancel hu)]
  have sub : (d-u)*j ≤ (h+d+1)*r := by
    exact Nat.mul_le_mul (by omega) hj
  have id' : g₁+(h+u+1)*j+(g₂+(h+d+1)*(r-j)) = g₁+g₂+((h+d+1)*r-(d-u)*j) := by omega
  rw [id'] at b
  have cc := cross (a:=h+l+d+1) (by omega) sub
  rcases le_total ((h+l+d+1)*j) ((h+d+1)*r-(d-u)*j) with sm|lg
  · rw [min_eq_left sm] at cc
    exact a.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left cc _)))
  · rw [min_eq_right lg] at cc
    exact b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left cc _)))

theorem twoBatches {g₁ g₂ u d e : ℕ} (hu : u ≤ d)
    (ht : T ≤ g₁*2^u) (hd : D ≤ g₂*2^d) (he : r+1 ≤ 2^e)
    (m : Batch R T D h l S E r) :
    S ≤ E+e+g₁+g₂+(h+l+d+1)*((h+d+1)*r)/(h+l+d+1+(d-u)) := by
  let V := g₁+g₂+(h+l+d+1)*((h+d+1)*r)/(h+l+d+1+(d-u))
  have z := sum_le_sum (s:=range (r+1)) (fun j hj => byHit m hu ht hd
    (Nat.le_of_lt_succ (mem_range.mp hj)))
  have total : (∑ j ∈ range (r+1), (bucket m j).card) =
      common T D l S * 2^S := by
    unfold bucket
    rw [sum_card_fiberwise_eq_card_filter univ (range (r+1)) (hit m)]
    have all : ∀ x, hit m x ∈ range (r+1) := by
      intro x
      have v := totals m x
      exact mem_range.mpr (by omega)
    simp only [all,filter_true,card_univ,Triple,Fintype.card_prod,common,mul_assoc,Bits,Fintype.card_fin]
  rw [total,sum_const,card_range,smul_eq_mul] at z
  have zz : common T D l S * 2^S ≤ common T D l S * 2^(E+e+V) := by
    apply z.trans
    apply (Nat.mul_le_mul_right _ he).trans
    rw [pow_add,pow_add]
    unfold V
    exact le_of_eq (by ring)
  have cp : 0 < common T D l S := by
    unfold common
    rw [Fintype.card_fun]
    simp only [Bits,Fintype.card_fin]
    positivity
  have out := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_mul_le_mul_left zz cp)
  unfold V at out
  omega
#print axioms twoBatches

-- A symbolic finite witness. X need not be evaluated on an actual machine.
-- N=2^L, L=2^48, X=N/L. For w=k=L, b=2L, S=N and E <= 1024L.
-- Either type of batch costs at most four probes per work word.
abbrev big : ℕ := 281474976710656
theorem finiteGap {x z : ℕ} (hx : 1025*big+1 ≤ x) (n : T+D=big*x)
    (ht : T ≤ 4*x) (he : E ≤ 1024*big) (hr : r+1 ≤ 2^(big+1))
    (slow : (big+42)*z ≤ big*x+(big+41))
    (m : Batch R T D big big (big*x) E r) :
    z < r ∧ (big+41)*z ≤ big*x ∧ big*x < (big+32)*r := by
  have b := twoBatches (u:=0) (d:=48) (g₁:=4*x) (g₂:=x) (e:=big+1)
    (by decide) (by simpa using ht) (by change D ≤ x*big;rw [Nat.mul_comm];omega) hr m
  unfold big at b slow hx he ⊢
  omega
#print axioms finiteGap

-- Supply the ceiling directly, also checking capacity and center geometry.
-- x = 2^L/L in the power-of-two example. No giant bit vector is evaluated.
theorem witness {x : ℕ} (hx : 1025*big+1 ≤ x) (n : T+D=big*x)
    (ht : T ≤ 4*x) (he : E ≤ 1024*big) (hr : r+1 ≤ 2^(big+1))
    (m : Batch R T D big big (big*x) E r) :
    let z := (big*x+(big+41))/(big+42)
    big*x ≤ z*(big+42) ∧ big*x/8+(big/4)*z ≤ (big*x-1)/2 ∧
    z < r ∧ (big+41)*z ≤ big*x ∧ big*x < (big+32)*r := by
  let z := (big*x+(big+41))/(big+42)
  have fee : (big+42)*z ≤ big*x+(big+41) := Nat.mul_div_le _ _
  refine ⟨?_,?_,finiteGap hx n ht he hr fee m⟩
  · unfold big;omega
  · unfold big at hx ⊢;omega

#print axioms witness
end
end Batch88


namespace Groups88
open Finset
set_option maxHeartbeats 1200000

-- Minimal shift requirement at a selected carrier group.
def Minimal (lo hi G s : ℕ) : Prop :=
  lo ≤ hi ∧ hi / 2^s - lo / 2^s ≤ G ∧
    ∀ t, t < s → G < hi / 2^t - lo / 2^t
theorem shiftCost {lo hi G s : ℕ} (z : Minimal lo hi G s) :
    2^s * G ≤ G + 2*(hi-lo) := by
  cases s with
  | zero => simp
  | succ t =>
    have p : 0 < (2:ℕ)^t := by positivity
    have u := z.2.2 t (Nat.lt_succ_self _)
    have v : lo / 2^t + (G+1) ≤ hi / 2^t := by omega
    have e := (Nat.le_div_iff_mul_le p).mp v
    have f := Nat.mod_add_div lo (2^t)
    have g := Nat.mod_lt lo p
    rw [Nat.pow_succ]
    have ord := z.1
    nlinarith only [e,f,g, Nat.sub_add_cancel ord, Nat.zero_le G]

theorem linear (s : ℕ) : 128*s ≤ 768+2^s := by
  by_cases q : s<7
  · exact (show 128*s ≤ 768 by omega).trans (Nat.le_add_right _ _)
  · induction s with
    | zero => omega
    | succ n ih =>
      by_cases z : n<7
      · have t : n=6 := by omega
        subst n;decide
      · have u := ih z
        have w := Nat.pow_le_pow_right (n:=2) (by decide) (show 7≤n by omega)
        rw [Nat.pow_succ]
        omega

theorem aggregate {a G : ℕ} (pos : 0 < G) (lo hi loss : Fin a → ℕ)
    (ok : ∀ i, Minimal (lo i) (hi i) G (loss i))
    (span : ∑ i, (hi i-lo i) ≤ 112*a*G) :
    ∑ i, loss i ≤ 8*a := by
  have each : ∀ i, 128 * G * loss i ≤ 769 * G + 2 * (hi i-lo i) := by
    intro i
    nlinarith only [Nat.mul_le_mul_right G (linear (loss i)),shiftCost (ok i)]
  have v := sum_le_sum (s:=univ) (fun i _ => each i)
  rw [← mul_sum,sum_add_distrib,← mul_sum (a:=2),sum_const,smul_eq_mul,card_fin] at v
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 128*G by positivity)
  nlinarith only [v,span,Nat.zero_le (a*G)]

-- Matching only the left anchor is insufficient. Both are inspected.
def tag (l x r : Bool) := decide (l=r ∧ l≠x)
theorem uniqueTag {α : Type} [DecidableEq α] (l x r : α → Bool) (k : α)
    (agree : l k=r k) (sorted : ∀ i, l i=r i → x i=l i) (i : α) :
    tag (l i) (if i=k then !(l i) else x i) (r i) = true ↔ i=k := by
  by_cases e : i=k
  · subst i;cases a : l k <;> simp [tag,← agree,a]
  · by_cases h : l i = r i
    · simp [e,tag,sorted i h]
    · simp [e,tag,h]

#print axioms aggregate
#print axioms uniqueTag
end Groups88



-- Stage 89. Extension of the batch results above.
namespace Reaudit
open Batch88 Finset
noncomputable section
set_option maxHeartbeats 2000000

-- The sets here are the addresses written by all legal nonclosing histories
-- for one host. Extending a history cannot add an address to a maximum.
theorem maximal {A : Type} [Fintype A] (hist : Finset (Finset A)) (ne : hist.Nonempty) :
    ∃ m ∈ hist, ∀ b ∈ hist, m ⊆ b → m = b := by
  obtain ⟨m,hm,h⟩ := hist.exists_max_image Finset.card ne
  exact ⟨m,hm,fun b hb sub => eq_of_subset_of_card_le sub (h b hb)⟩

-- Pack values on any set having at most n members into n positions.
variable {A B : Type} [Inhabited B]
def vec {n : ℕ} (s : Finset A) (_h : s.card ≤ n) (v : A → B) : Fin n → B :=
  let em := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  fun i => if hi : i.val < s.card then v (em.symm ⟨i.val,hi⟩).val else default

theorem vecAt {n : ℕ} {s t : Finset A} {hs : s.card ≤ n} {ht : t.card ≤ n}
    {v w : A → B} (st : s=t) (eq : vec s hs v = vec t ht w)
    (i : A) (hi : i ∈ s) : v i = w i := by
  subst t
  let em := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let j := em ⟨i,hi⟩
  have q := congrFun eq ⟨j.val,lt_of_lt_of_le j.isLt hs⟩
  simp only [vec,dite_eq_left j.isLt] at q
  change v (em.symm (em ⟨i,hi⟩)).val = w (em.symm (em ⟨i,hi⟩)).val at q
  simpa using q

variable {T D h l S E r : ℕ} {R : Bool} (m : Batch R T D h l S E r)
abbrev Host (T D l : ℕ) := Pos T D → Bits l

-- Slots need only be injective for the current host. Each host may have
-- a different set of usable addresses. No slot table is given to the program.
structure Cover where
  slot : Host T D l → Pos T D → Fin r
  backAt : Host T D l → Fin r → Pos T D
  inverse : ∀ x i, m.paid x i = true → backAt x.1 (slot x.1 i) = i

def seen (x : Triple T D l S) :=
  (univ.filter fun i : Fin T => m.paid x (m.perm x (.inl i)) = true).image
     (fun i => m.perm x (.inl i))

theorem paidSeen {x : Triple T D l S} {i : Pos T D} (hx : i ∈ seen m x) :
    m.paid x i = true := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hk).2

theorem seenBound (x : Triple T D l S) : (seen m x).card ≤ hit m x := by
  unfold seen
  apply card_image_le.trans
  unfold hit
  have a := sum_boole (R:=ℕ) (fun i : Fin T => m.paid x (m.perm x (.inl i)) = true) univ
  simp only [Nat.cast_id] at a
  rw [← a]
  apply sum_le_sum
  intro i _
  cases m.paid x (m.perm x (.inl i)) <;> simp

def value (x : Triple T D l S) := if R then m.mem x else m.post x
theorem smallInj {x y : Triple T D l S} (hx : x.1=y.1) (hs : side (R:=R) x = side (R:=R) y)
    (he : state m x = state m y) (hc : seen m x = seen m y)
    (eq : ∀ i ∈ seen m x, value m x i=value m y i) : x=y := by
  apply Prod.ext hx
  cases R with
  | true =>
    simp only [side,state,value,ite_true] at he hs eq
    refine Prod.ext (m.output rfl x y he hs ?_) hs
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have e := m.next x y he hs i ih
      by_cases inc : m.perm x (.inl i) ∈ seen m x
      · rw [eq _ inc,e]
      have xx : m.paid x (m.perm x (.inl i)) = false := by
        by_contra! q
        exact inc (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by simpa using q⟩,rfl⟩)
      rw [hc,e] at inc
      have yy : m.paid y (m.perm y (.inl i)) = false := by
        by_contra! q
        exact inc (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by simpa using q⟩,rfl⟩)
      rw [m.intact _ _ xx,m.intact _ _ yy,hx,e]
  | false =>
    simp only [side,state,value,Bool.false_eq_true,ite_false] at he hs eq
    refine Prod.ext hs (m.written rfl x y he ?_)
    have spare : ∀ z i, i ∉ seen m z → m.post z i = m.mem z i := by
      intro z i out
      obtain ⟨u,rfl⟩ := (m.perm z).surjective i
      cases u with
      | inr k => exact m.tail z k
      | inl k =>
        apply m.unchanged
        by_contra! q
        exact out (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,by simpa using q⟩,rfl⟩)
    funext i
    by_cases inc : i ∈ seen m x
    · exact eq _ inc
    rw [spare x i inc,m.prior x y hx hs]
    rw [hc] at inc
    exact (spare y i inc).symm


variable (c : Cover m)
def keys (x : Triple T D l S) : Finset (Fin r) := (seen m x).image (c.slot x.1)
theorem unpack (x : Triple T D l S) :
    (keys m c x).image (c.backAt x.1) = seen m x := by
  rw [keys,image_image]
  apply Eq.trans _ (show (seen m x).image id = seen m x from image_id)
  apply image_congr
  intro i hi
  exact c.inverse x i (paidSeen m hi)

def small (k : ℕ) := univ.filter fun x => hit m x ≤ k
include c in
theorem smallCount (k : ℕ) :
    (small m k).card ≤ common T D l S * 2^E * 2^(r+(h+l)*k) := by
  let inst : Inhabited (Cell h l) := ⟨(zH h,zH l)⟩
  let enc : ↥(small m k) → ((Host T D l × Bits S) × Bits E) × (Finset (Fin r) × (Fin k → Cell h l)) :=
    fun x => (((x.val.1,side (R:=R) x.val),state m x.val),keys m c x.val,
      vec (seen m x.val) ((seenBound m x.val).trans (mem_filter.mp x.property).2) (value m x.val))
  have inj : Function.Injective enc := by
    intro x y e
    have hx : x.val.1=y.val.1 := congrArg (fun t => t.1.1.1) e
    have kk : keys m c x.val = keys m c y.val := congrArg (fun t => t.2.1) e
    have hxy : seen m x.val=seen m y.val := by rw [← unpack m c x.val,← unpack m c y.val,kk,hx]
    apply Subtype.ext
    apply smallInj m hx (congrArg (fun t => t.1.1.2) e) (congrArg (fun t => t.1.2) e) hxy
    exact vecAt (hs:=(seenBound m x.val).trans (mem_filter.mp x.property).2)
       (ht:=(seenBound m y.val).trans (mem_filter.mp y.property).2) hxy (congrArg (fun t => t.2.2) e)
  have card := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
     Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_finset,Fintype.card_fin] at card
  simpa only [common,Host,Cell,Bits,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    pow_add,pow_mul] using card


-- Construct slots for any fixed, host-specific cap, without requiring
-- its membership function as an oracle of the machine.
theorem fixedCover (pr : 0<r) (pt : 0<T)
    (w : Host T D l → Finset (Pos T D))
    (cap : ∀ a, (w a).card ≤ r)
    (sub : ∀ x i, m.paid x i = true → i ∈ w x.1) : Nonempty (Cover m) := by
  let f := fun a => Fintype.equivFinOfCardEq (Fintype.card_coe (w a))
  let toS := fun a i => if hi : i ∈ w a then
    (⟨(f a ⟨i,hi⟩).val, lt_of_lt_of_le (f a ⟨i,hi⟩).isLt (cap a)⟩ : Fin r) else ⟨0,pr⟩
  let out := fun a (j : Fin r) => if hj : j.val < (w a).card then
    ((f a).symm ⟨j.val,hj⟩).val else (Sum.inl (⟨0,pt⟩ : Fin T))
  refine ⟨⟨toS,out,?_⟩⟩
  intro x i hi
  have hv := sub x i hi
  simp only [out,toS,dite_eq_left hv,dite_eq_left (f x.1 ⟨i,hv⟩).isLt]
  exact congrArg Subtype.val ((f x.1).symm_apply_apply ⟨i,hv⟩)

theorem allLabels :
    (univ : Finset (Triple T D l S)).card = common T D l S * 2^S := by
  simp only [card_univ,Triple,Fintype.card_prod,common,mul_assoc,Bits,Fintype.card_fin]

include c in
theorem cut {u d g₁ g₂ k v e : ℕ} (hd : D ≤ g₂*2^d)
    (ht : T ≤ g₁*2^u) (hu : u ≤ d) (hk : k+1 ≤ r)
    (he : r+1 ≤ 2^e) (a : r+(h+l)*k ≤ v)
    (b : g₁+(h+u+1)*(k+1)+(g₂+(h+d+1)*(r-(k+1))) ≤ v)
    (cc : g₁+(h+u+1)*(k+2)+(g₂+(h+d+1)*(r-(k+2)))+e ≤ v) :
    S ≤ E+v+2 := by
  let C := common T D l S * 2^E
  let f := fun j => (bucket m j).card
  let t := range (r+1) \ range (k+2)
  have main : (∑ j ∈ range (r+1), f j) = common T D l S * 2^S := by
    unfold f bucket
    rw [sum_card_fiberwise_eq_card_filter univ (range (r+1)) (hit m)]
    have all : ∀ x, hit m x ∈ range (r+1) := by
      intro x
      have q := totals m x
      exact mem_range.mpr (by omega)
    simp only [all,filter_true,allLabels]
  have lo : (∑ j ∈ range (k+1), f j) ≤ C*2^v := by
    unfold f bucket
    rw [sum_card_fiberwise_eq_card_filter univ (range (k+1)) (hit m)]
    simp only [mem_range,Nat.lt_succ_iff]
    exact (smallCount m c k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) a))
  have mid : f (k+1) ≤ C*2^v := by
    have v1 := secondCount (j:=k+1) m ht hd
    rw [← pow_add] at v1
    exact v1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) b))
  have tail : (∑ j ∈ t, f j) ≤ C*2^v := by
    let w := g₁+(h+u+1)*(k+2)+(g₂+(h+d+1)*(r-(k+2)))
    have each : ∀ j ∈ t, f j ≤ C*2^w := by
      intro j hj
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
      simp only [mem_range] at h1 h2
      have v1 := secondCount (j:=j) m ht hd
      rw [← pow_add] at v1
      apply v1.trans
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide)
      unfold w
      have t1 := Nat.sub_add_cancel (show j≤r by omega)
      have t2 := Nat.sub_add_cancel (show k+2≤r by omega)
      nlinarith only [congrArg (fun n => (h+d+1)*n) t1,congrArg (fun n => (h+d+1)*n) t2,
        Nat.mul_le_mul_left (d-u) (show k+2 ≤ j by omega),
        congrArg (fun n => n*j) (Nat.sub_add_cancel hu),
        congrArg (fun n => n*(k+2)) (Nat.sub_add_cancel hu)]
    have sub : t.card ≤ 2^e := by
      apply le_trans (card_le_card (sdiff_subset (s:=range (r+1)) (t:=range (k+2))))
      rwa [card_range]
    apply (sum_le_sum each).trans
    rw [sum_const,smul_eq_mul]
    apply (Nat.mul_le_mul_right _ sub).trans
    rw [mul_comm, mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) cc)
  have split : (∑ j ∈ t, f j) + (∑ j ∈ range (k+2), f j) = common T D l S * 2^S :=
    (sum_sdiff (range_mono (show k+2≤r+1 by omega)) (f:=f)).trans main
  rw [sum_range_succ] at split
  have z : common T D l S * 2^S ≤ common T D l S * 2^(E+v+2) := by
    rw [pow_add,pow_add,← mul_assoc,← mul_assoc]
    change common T D l S * 2^S ≤ C*2^v*4
    omega
  have cp : 0 < common T D l S := by
    unfold common
    rw [Fintype.card_fun]
    simp only [Bits,Fintype.card_fin]
    positivity
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_mul_le_mul_left z cp)


-- Finite instance. Keep the size parameters symbolic so no arrays are evaluated.
theorem exclusion (dim : T+D=134217728) (probes : T=11520)
    (width : h=27) (low : l=27) (msg : S=77760) (ext : E≤1728) (budget : r≤2061)
    (cohort : Nonempty (Cover m)) : False := by
  obtain ⟨alg⟩ := cohort
  by_cases rr : 1371≤r
  · have bound := cut m alg (u:=3) (d:=17) (g₁:=1440) (g₂:=1024) (k:=1369) (e:=12) (v:=76029)
      (by omega) (by omega) (by decide) (by omega) (by omega)
      (by subst h l;omega) (by subst h;omega) (by subst h;omega)
    omega
  · have eq : (small m 1370) = univ := by
      ext x
      have lim := totals m x
      simp only [small,mem_filter,mem_univ,true_and,iff_true]
      omega
    have v := smallCount m alg 1370
    rw [eq,allLabels, mul_assoc] at v
    have cp : 0 < common T D l S := by
      unfold common; rw [Fintype.card_fun]
      simp only [Bits,Fintype.card_fin];positivity
    have vd := Nat.le_of_mul_le_mul_left v cp
    rw [← pow_add] at vd
    have s := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp vd
    subst h l;omega

theorem affordable :
    (77760+37)/38 = 2047 ∧ 2^25+2047*2^14 ≤ (134217728-1)/2 ∧
    2047*38 ≥ 77760 ∧ 2047 < 2062 := by decide

-- No external membership oracle. A host-only set is enough after a maximal prefix.
theorem finiteLo (dim : T+D=134217728) (probes : T=11520)
    (width : h=27) (low : l=27) (msg : S=77760) (ext : E≤1728) (pr : 0<r)
    (w : Host T D l → Finset (Pos T D))
    (cap : ∀ a, (w a).card ≤ r)
    (sub : ∀ x i, m.paid x i = true → i ∈ w x.1) : 2062 ≤ r := by
  by_contra! bd
  exact exclusion m dim probes width low msg ext (by omega) (fixedCover m pr (by omega) w cap sub)

-- This interface quantifies over ALL prefix choices before specializing
-- to a maximal one. No fixed set or determinism of the prefix choice is
-- postulated for the unrestricted, unconditioned machine.
abbrev History (T D l : ℕ) := Host T D l → Finset (Finset (Pos T D))
abbrev Choice (hs : History T D l) := ∀ a, ↥(hs a)
structure Resumable (R : Bool) (T D h l S E r : ℕ) where
  histories : History T D l
  starts : ∀ a, (histories a).Nonempty
  bound : ∀ a, ∀ z ∈ histories a, z.card ≤ r
  run : Choice histories → Batch R T D h l S E r
  extend : ∀ w x, ∃ z ∈ histories x.1, (w x.1).val ⊆ z ∧
                   ∀ i, (run w).paid x i = true → i ∈ z

theorem resumedLo (f : Resumable R T D h l S E r) (dim : T+D=134217728)
    (probes : T=11520) (width : h=27) (low : l=27) (msg : S=77760)
    (ext : E≤1728) (pr : 0<r) : 2062 ≤ r := by
  classical
  have ex : ∀ a, ∃ z : ↥(f.histories a), ∀ b ∈ f.histories a, z.val ⊆ b → z.val = b := by
    intro a
    obtain ⟨z,mz,prop⟩ := maximal (f.histories a) (f.starts a)
    exact ⟨⟨z,mz⟩,prop⟩
  let w : Choice f.histories := fun a => Classical.choose (ex a)
  refine finiteLo (f.run w) dim probes width low msg ext pr
    (fun a => (w a).val) (fun a => f.bound a _ (w a).property) ?_
  intro x i paid
  obtain ⟨z,mz,sub,cover⟩ := f.extend w x
  have eq : (w x.1).val = z := Classical.choose_spec (ex x.1) z mz sub
  rw [eq];exact cover i paid

#print axioms resumedLo
#print axioms finiteLo
#print axioms maximal
#print axioms fixedCover
#print axioms cut
#print axioms exclusion
#print axioms affordable
end
end Reaudit

