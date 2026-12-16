import Target
open scoped Classical
abbrev krSurj (a b : ℕ) := {f : Fin b → Fin a // Function.Surjective f}
abbrev krGraph {d : ℕ} (w : Fin (d+1) → ℕ) :=
  (i : Fin d) → krSurj (w i.castSucc) (w i.succ)
abbrev krGroup {d : ℕ} (w : Fin (d+1) → ℕ) :=
  (i : Fin (d+1)) → Equiv.Perm (Fin (w i))

def krRelabel {d : ℕ} {w : Fin (d+1) → ℕ} (s : krGroup w) (g : krGraph w) :
    krGraph w := fun i =>
  ⟨fun x => s i.castSucc ((g i).val ((s i.succ).symm x)),
    (s i.castSucc).surjective.comp ((g i).property.comp (s i.succ).symm.surjective)⟩

def krAction {d : ℕ} (w : Fin (d+1) → ℕ) : MulAction (krGroup w) (krGraph w) where
  smul := krRelabel
  one_smul g := by
    funext i
    apply Subtype.ext
    funext x
    rfl
  mul_smul s t g := by
    funext i
    apply Subtype.ext
    funext x
    rfl

def krEqv {a b : ℕ} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) (f : krSurj a b) :=
  ∀ x, p (f.val x) = f.val (q x)

lemma krRelabelEq {d : ℕ} {w : Fin (d+1) → ℕ} (s : krGroup w) (g h : krGraph w) :
    krRelabel s g = h ↔ ∀ i x, s i.castSucc ((g i).val x) = (h i).val (s i.succ x) := by
  constructor
  · rintro rfl i x
    simp [krRelabel]
  · intro hh
    funext i
    apply Subtype.ext
    funext x
    simp [krRelabel, hh]

def krFixed {d : ℕ} {w : Fin (d+1) → ℕ} (s : krGroup w) :
    {g : krGraph w // krRelabel s g = g} ≃
      ((i : Fin d) → {f : krSurj (w i.castSucc) (w i.succ) //
        krEqv (s i.castSucc) (s i.succ) f}) where
  toFun g i := ⟨g.val i, (krRelabelEq s g.val g.val).mp g.property i⟩
  invFun f := ⟨fun i => (f i).val, (krRelabelEq s _ _).mpr fun i => (f i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

open scoped Classical
open MulAction

def krSame {d : ℕ} {w : Fin (d+1) → ℕ} (g h : krGraph w) :=
  ∃ s : krGroup w, ∀ i x, s i.castSucc ((g i).val x) = (h i).val (s i.succ x)

lemma krBurnside {d : ℕ} (w : Fin (d+1) → ℕ) :
    Nat.card (Quot (krSame (w := w))) * (∏ i, (w i).factorial) =
    ∑ s : krGroup w, ∏ i : Fin d,
      Nat.card {f : krSurj (w i.castSucc) (w i.succ) // krEqv (s i.castSucc) (s i.succ) f} := by
  letI := krAction w
  letI : Fintype (Quotient (orbitRel (krGroup w) (krGraph w))) := Fintype.ofFinite _
  have he : krSame (w := w) = (orbitRel (krGroup w) (krGraph w)).r := by
    funext g h
    apply propext
    change krSame g h ↔ g ∈ orbit (krGroup w) h
    rw [mem_orbit_symm, mem_orbit_iff]
    exact exists_congr fun s => (krRelabelEq s g h).symm
  have hc : Fintype.card (krGroup w) = ∏ i, (w i).factorial := by
    rw [Fintype.card_pi]
    simp [Fintype.card_perm]
  rw [he, ← hc]
  change Nat.card (Quotient (orbitRel (krGroup w) (krGraph w))) * _ = _
  rw [Nat.card_eq_fintype_card, ← sum_card_fixedBy_eq_card_orbits_mul_card_group]
  apply Finset.sum_congr rfl
  intro s _
  have hh : fixedBy (krGraph w) s ≃
      ((i : Fin d) → {f : krSurj (w i.castSucc) (w i.succ) // krEqv (s i.castSucc) (s i.succ) f}) :=
    krFixed s
  rw [Fintype.card_congr hh, Fintype.card_pi]
  simp only [Nat.card_eq_fintype_card]

open Finset Function
open scoped Classical

noncomputable def krOrbit {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) :=
  (univ : Finset (Fin n)).image fun k => (p^k.val) x

noncomputable def krLeaders {n : ℕ} (p : Equiv.Perm (Fin n)) :=
  univ.filter fun x => ∀ y ∈ krOrbit p x, x ≤ y

lemma krPeriod {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) :
    0 < minimalPeriod p x := minimalPeriod_pos_of_mem_periodicPts (p.injective.mem_periodicPts x)

lemma krOrbitMem {n : ℕ} (p : Equiv.Perm (Fin n)) (x y : Fin n) :
    y ∈ krOrbit p x ↔ ∃ i : ℕ, p^[i] x = y := by
  constructor
  · intro h
    obtain ⟨i, _, e⟩ := mem_image.mp h
    exact ⟨i.val, by simpa only [Equiv.Perm.coe_pow] using e⟩
  · rintro ⟨i, rfl⟩
    have h : minimalPeriod p x ≤ n := by
      simpa using (minimalPeriod_le_card (f := p) (x := x))
    refine mem_image.mpr ⟨⟨i % minimalPeriod p x, lt_of_lt_of_le (Nat.mod_lt _ (krPeriod p x)) h⟩,
      mem_univ _, ?_⟩
    simp only [Equiv.Perm.coe_pow, iterate_mod_minimalPeriod_eq]

lemma krOrbitCard {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) :
    (krOrbit p x).card = minimalPeriod p x := by
  have h : krOrbit p x = (range (minimalPeriod p x)).image fun i => p^[i] x := by
    ext y
    rw [krOrbitMem]
    constructor
    · rintro ⟨i, rfl⟩
      exact mem_image.mpr ⟨i % minimalPeriod p x, mem_range.mpr (Nat.mod_lt _ (krPeriod p x)),
        iterate_mod_minimalPeriod_eq⟩
    · intro hh
      obtain ⟨i, _, he⟩ := mem_image.mp hh
      exact ⟨i, he⟩
  rw [h, card_image_of_injOn, card_range]
  exact fun _ hi _ hj => iterate_injOn_Iio_minimalPeriod (mem_range.mp hi) (mem_range.mp hj)

open Finset Function
open scoped Classical

lemma krSelf {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) : x ∈ krOrbit p x :=
  (krOrbitMem p x x).mpr ⟨0, rfl⟩

lemma krOrbitStep {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) :
    krOrbit p (p x) = krOrbit p x := by
  ext y
  rw [krOrbitMem, krOrbitMem]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i+1, iterate_succ_apply p i x⟩
  · rintro ⟨i,rfl⟩
    refine ⟨i + minimalPeriod p x - 1, ?_⟩
    rw [← iterate_succ_apply, show (i + minimalPeriod p x - 1).succ = i + minimalPeriod p x by have := krPeriod p x; omega,
      iterate_add_minimalPeriod_eq]

lemma krOrbitSame {n : ℕ} {p : Equiv.Perm (Fin n)} {x y : Fin n} (h : y ∈ krOrbit p x) :
    krOrbit p y = krOrbit p x := by
  obtain ⟨i, rfl⟩ := (krOrbitMem p x y).mp h
  clear h
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', krOrbitStep, ih]

noncomputable def krLeader {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) : ↥(krLeaders p) :=
  let y := (krOrbit p x).min' ⟨x, krSelf p x⟩
  ⟨y, mem_filter.mpr ⟨mem_univ _, by
    have h : y ∈ krOrbit p x := min'_mem _ ⟨x, krSelf p x⟩
    rw [krOrbitSame h]
    exact fun z hz => min'_le _ z hz⟩⟩

lemma krLeadMem {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) :
    (krLeader p x).val ∈ krOrbit p x := min'_mem _ ⟨x,krSelf p x⟩

lemma krLeadLe {n : ℕ} (p : Equiv.Perm (Fin n)) (x y : Fin n) (h : y ∈ krOrbit p x) :
    (krLeader p x).val ≤ y := min'_le _ _ h

lemma krLeaderEq {n : ℕ} {p : Equiv.Perm (Fin n)} {x y : Fin n}
    (h : y ∈ krOrbit p x) : krLeader p y = krLeader p x := by
  apply Subtype.ext
  apply le_antisymm
  · apply krLeadLe
    rw [krOrbitSame h]
    exact krLeadMem _ _
  · apply krLeadLe
    rw [← krOrbitSame h]
    exact krLeadMem _ _

lemma krLeaderSelf {n : ℕ} {p : Equiv.Perm (Fin n)} (x : ↥(krLeaders p)) :
    krLeader p x.val = x := by
  apply Subtype.ext
  exact le_antisymm (krLeadLe _ _ _ (krSelf p x.val))
    ((mem_filter.mp x.property).2 _ (krLeadMem _ _))

lemma krFromLeader {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ krOrbit p (krLeader p x).val := by
  have h : (krLeader p x).val ∈ krOrbit p x := krLeadMem p x
  rw [krOrbitSame h]
  exact krSelf p x

open Finset Function
open scoped Classical

noncomputable def krDist {b : ℕ} (q : Equiv.Perm (Fin b)) (x : Fin b) : ℕ :=
  Classical.choose ((krOrbitMem q _ _).mp (krFromLeader q x))

lemma krDistSpec {b : ℕ} (q : Equiv.Perm (Fin b)) (x : Fin b) :
    q^[krDist q x] (krLeader q x).val = x :=
  Classical.choose_spec ((krOrbitMem q _ _).mp (krFromLeader q x))

lemma krTransport {a b : ℕ} {p : Equiv.Perm (Fin a)} {q : Equiv.Perm (Fin b)}
    {x : Fin b} {y : Fin a} (hy : IsPeriodicPt p (minimalPeriod q x) y)
    {i j : ℕ} (h : q^[i] x = q^[j] x) : p^[i] y = p^[j] y := by
  have heq : i % minimalPeriod q x = j % minimalPeriod q x := by
    apply (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (Nat.mod_lt i (krPeriod q x)) (Nat.mod_lt j (krPeriod q x))).mp
    rw [iterate_mod_minimalPeriod_eq, iterate_mod_minimalPeriod_eq, h]
  rw [← hy.iterate_mod_apply i, ← hy.iterate_mod_apply j, heq]

noncomputable def krGood {a b : ℕ} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) (A : Finset (Fin a))
    (x : ↥(krLeaders q)) :=
  A.filter fun y => (p^(krOrbit q x.val).card) y = y

noncomputable def krExtend {a b : ℕ} {p : Equiv.Perm (Fin a)} {q : Equiv.Perm (Fin b)}
    {A : Finset (Fin a)} (f : ∀ x, ↥(krGood p q A x)) (x : Fin b) :=
  p^[krDist q x] (f (krLeader q x)).val

lemma krExtendStep {a b : ℕ} {p : Equiv.Perm (Fin a)} {q : Equiv.Perm (Fin b)}
    {A : Finset (Fin a)} (f : ∀ x, ↥(krGood p q A x))
    (x : ↥(krLeaders q)) (i : ℕ) :
    krExtend f (q^[i] x.val) = p^[i] (f x).val := by
  have hm : q^[i] x.val ∈ krOrbit q x.val := (krOrbitMem _ _ _).mpr ⟨i,rfl⟩
  have hl := (krLeaderEq hm).trans (krLeaderSelf x)
  have hh := krDistSpec q (q^[i] x.val)
  rw [hl] at hh
  have hy : IsPeriodicPt p (minimalPeriod q x.val) (f x).val := by
    have h := (mem_filter.mp (f x).property).2
    rw [krOrbitCard, Equiv.Perm.coe_pow] at h
    exact h
  unfold krExtend
  rw [show (f (krLeader q (q^[i] x.val))).val = (f x).val from
    congrArg (fun z => (f z).val) hl]
  exact krTransport (p := p) (q := q) hy hh

open Finset
open scoped Classical

lemma krCancel {α : Type} [DecidableEq α] (s t : Finset α) (ht : t ⊆ s) :
    (∑ u ∈ s.powerset, if t ⊆ u then (-1 : ℤ)^(s.card-u.card) else 0) =
      if t = s then 1 else 0 := by
  rw [← sum_filter]
  have he : (s.powerset.filter fun u => t ⊆ u) =
      (s \ t).powerset.image (fun v => s \ v) := by
    ext u
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨a,b⟩
      refine ⟨s \ u, ?_, ?_⟩
      · exact fun x hx => mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
          fun h => (mem_sdiff.mp hx).2 (b h)⟩
      · ext x
        simp only [mem_sdiff]
        exact ⟨fun h => by tauto, fun h => ⟨a h, fun hh => hh.2 h⟩⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨sdiff_subset, fun x hx => mem_sdiff.mpr ⟨ht hx,
        fun h => (mem_sdiff.mp (hv h)).2 hx⟩⟩
  have hh : ∀ v ∈ (s \ t).powerset, v ⊆ s :=
    fun v hv => (mem_powerset.mp hv).trans sdiff_subset
  rw [he, sum_image]
  · trans ∑ v ∈ (s \ t).powerset, (-1 : ℤ)^v.card
    · apply sum_congr rfl
      intro v hv
      have hv' := hh v hv
      rw [card_sdiff_of_subset hv', Nat.sub_sub_self (card_le_card hv')]
    · rw [sum_powerset_neg_one_pow_card]
      have e : s \ t = ∅ ↔ t = s := by
        rw [sdiff_eq_empty_iff_subset]
        exact ⟨fun a => Subset.antisymm ht a, fun a => a ▸ Subset.rfl⟩
      simp only [e]
  · intro u hu v hv h
    change s \ u = s \ v at h
    have hu' := hh u hu
    have hv' := hh v hv
    ext x
    have e := Finset.ext_iff.mp h x
    simp only [mem_sdiff] at e
    exact ⟨fun hx => by have := hu' hx; tauto, fun hx => by have := hv' hx; tauto⟩

open Finset Function
open scoped Classical

abbrev krMaps {a b : ℕ} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) (A : Finset (Fin a)) :=
  {f : Fin b → Fin a // (∀ x, p (f x) = f (q x)) ∧ ∀ x, f x ∈ A}

lemma krIter {a b : ℕ} {p : Equiv.Perm (Fin a)} {q : Equiv.Perm (Fin b)}
    (f : Fin b → Fin a) (hf : ∀ x, p (f x) = f (q x)) (x : Fin b) (i : ℕ) :
    p^[i] (f x) = f (q^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', iterate_succ_apply', ih, hf]

noncomputable def krChoice {a b : ℕ} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b))
    (A : Finset (Fin a)) (ha : ∀ y ∈ A, ∀ i : ℕ, p^[i] y ∈ A) :
    krMaps p q A ≃ ((x : ↥(krLeaders q)) → ↥(krGood p q A x)) where
  toFun f x := ⟨f.val x.val, mem_filter.mpr ⟨f.property.2 _, by
    rw [krOrbitCard, Equiv.Perm.coe_pow, krIter f.val f.property.1, iterate_minimalPeriod]⟩⟩
  invFun g := ⟨krExtend g, by
    constructor
    · intro x
      obtain ⟨i,hi⟩ := (krOrbitMem _ _ _).mp (krFromLeader q x)
      let y := krLeader q x
      change q^[i] y.val = x at hi
      have e := krExtendStep g y (i+1)
      rw [iterate_succ_apply', iterate_succ_apply', hi] at e
      have h := krExtendStep g y i
      rw [hi] at h
      rw [h, e]
    · intro x
      exact ha _ (mem_filter.mp (g (krLeader q x)).property).1 _⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    change p^[krDist q x] (f.val (krLeader q x).val) = f.val x
    rw [krIter f.val f.property.1, krDistSpec]
  right_inv g := by
    funext x
    apply Subtype.ext
    exact krExtendStep g x 0

open Finset Function
open scoped Classical

lemma krMapsCard {a b : ℕ} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b))
    (A : Finset (Fin a)) (ha : ∀ y ∈ A, ∀ i : ℕ, p^[i] y ∈ A) :
    (Nat.card (krMaps p q A) : ℤ) =
      ∏ x ∈ krLeaders q, ((A.filter (fun y => (p^(krOrbit q x).card) y = y)).card : ℤ) := by
  rw [Nat.card_congr (krChoice p q A ha), Nat.card_eq_fintype_card, Fintype.card_pi]
  rw [Nat.cast_prod, ← Finset.prod_attach (krLeaders q)]
  apply Finset.prod_congr rfl
  intro x _
  exact congrArg (fun n : ℕ => (n : ℤ)) (Fintype.card_coe (krGood p q A x))

lemma krClosed {a : ℕ} (p : Equiv.Perm (Fin a)) (s : Finset (Fin a))
    (y : Fin a) (hy : y ∈ s.biUnion (krOrbit p)) (i : ℕ) :
    p^[i] y ∈ s.biUnion (krOrbit p) := by
  obtain ⟨x,hx,he⟩ := mem_biUnion.mp hy
  refine mem_biUnion.mpr ⟨x,hx,?_⟩
  rw [← krOrbitSame he]
  exact (krOrbitMem _ _ _).mpr ⟨i,rfl⟩

lemma krAllowed {a : ℕ} (p : Equiv.Perm (Fin a)) (s : Finset (Fin a))
    (hs : s ⊆ krLeaders p) (y : Fin a) :
    y ∈ s.biUnion (krOrbit p) ↔ (krLeader p y).val ∈ s := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := mem_biUnion.mp h
    rw [krLeaderEq he]
    have hl := krLeaderSelf (p := p) ⟨x,hs hx⟩
    exact (congrArg Subtype.val hl).symm ▸ hx
  · intro h
    exact mem_biUnion.mpr ⟨_, h, krFromLeader p y⟩

open Finset Function
open scoped Classical

noncomputable def krHits {a b : ℕ} (p : Equiv.Perm (Fin a)) (f : Fin b → Fin a) :=
  univ.image fun x => (krLeader p (f x)).val

lemma krHitsSub {a b : ℕ} (p : Equiv.Perm (Fin a)) (f : Fin b → Fin a) :
    krHits p f ⊆ krLeaders p := by
  intro y hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp hy
  exact (krLeader p (f x)).property

lemma krOnto {a b : ℕ} {p : Equiv.Perm (Fin a)} {q : Equiv.Perm (Fin b)}
    (f : Fin b → Fin a) (hf : ∀ x, p (f x) = f (q x)) :
    Surjective f ↔ krHits p f = krLeaders p := by
  constructor
  · intro h
    apply Subset.antisymm (krHitsSub p f)
    intro y hy
    obtain ⟨x,hx⟩ := h y
    refine mem_image.mpr ⟨x,mem_univ _,?_⟩
    rw [hx]
    exact congrArg Subtype.val (krLeaderSelf (p := p) ⟨y,hy⟩)
  · intro h y
    have he : (krLeader p y).val ∈ krHits p f :=
      (congrArg (fun s : Finset (Fin a) => (krLeader p y).val ∈ s) h).mpr (krLeader p y).property
    obtain ⟨x,_,hx⟩ := mem_image.mp he
    have ht := krFromLeader p y
    rw [← hx, krOrbitSame (show (krLeader p (f x)).val ∈ krOrbit p (f x) from krLeadMem _ _)] at ht
    obtain ⟨i,hi⟩ := (krOrbitMem _ _ _).mp ht
    exact ⟨q^[i] x, (krIter f hf x i).symm.trans hi⟩

lemma krInside {a b : ℕ} (p : Equiv.Perm (Fin a)) (f : Fin b → Fin a)
    (s : Finset (Fin a)) (hs : s ⊆ krLeaders p) :
    krHits p f ⊆ s ↔ ∀ x, f x ∈ s.biUnion (krOrbit p) := by
  simp [krHits, Finset.subset_iff, krAllowed p s hs]

open Finset Function
open scoped Classical

lemma krIE {α β : Type} [DecidableEq α] [Fintype β] (L : Finset α)
    (h : β → Finset α) (hh : ∀ x, h x ⊆ L) :
    (Nat.card {x // h x = L} : ℤ) =
    ∑ s ∈ L.powerset, (-1:ℤ)^(L.card-s.card) * Nat.card {x // h x ⊆ s} := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have e (P : β → Prop) [DecidablePred P] :
      ((univ.filter P).card : ℤ) = ∑ x, if P x then 1 else 0 := by
    rw [← sum_filter]
    simp
  simp only [e, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm (s := L.powerset)]
  exact sum_congr rfl fun x _ => (krCancel L (h x) (hh x)).symm

abbrev krAll {a b : ℕ} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) :=
  {f : Fin b → Fin a // ∀ x, p (f x) = f (q x)}

noncomputable def krFullEquiv {a b : ℕ} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) :
    {f : krSurj a b // krEqv p q f} ≃
    {f : krAll p q // krHits p f.val = krLeaders p} where
  toFun f := ⟨⟨f.val.val, f.property⟩, (krOnto _ f.property).mp f.val.property⟩
  invFun f := ⟨⟨f.val.val, (krOnto _ f.val.property).mpr f.property⟩, f.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def krInsideEquiv {a b : ℕ} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b))
    (s : Finset (Fin a)) (hs : s ⊆ krLeaders p) :
    {f : krAll p q // krHits p f.val ⊆ s} ≃ krMaps p q (s.biUnion (krOrbit p)) where
  toFun f := ⟨f.val.val, f.val.property, (krInside _ _ s hs).mp f.property⟩
  invFun f := ⟨⟨f.val,f.property.1⟩,(krInside _ _ s hs).mpr f.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma krFixedCount {a b : ℕ} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) :
    (Nat.card {f : krSurj a b // krEqv p q f} : ℤ) =
    ∑ s ∈ (krLeaders p).powerset, (-1:ℤ)^((krLeaders p).card-s.card) *
      ∏ x ∈ krLeaders q, (((s.biUnion (krOrbit p)).filter
        (fun y => (p^(krOrbit q x).card) y = y)).card : ℤ) := by
  rw [Nat.card_congr (krFullEquiv p q), krIE (krLeaders p)
    (fun f : krAll p q => krHits p f.val) (fun f => krHitsSub _ _)]
  apply sum_congr rfl
  intro s hs
  rw [Nat.card_congr (krInsideEquiv p q s (mem_powerset.mp hs)), krMapsCard p q _ (krClosed p s)]



theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro d w _ _
  have h := congrArg (Nat.cast : ℕ → ℤ) (krBurnside w)
  simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_prod, krFixedCount] at h
  exact h
