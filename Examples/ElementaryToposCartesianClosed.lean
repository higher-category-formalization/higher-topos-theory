import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed

/-!
# Concrete Examples and Negative Controls for HTT Remark 6.1.3.11

1. **Positive witnesses**:
   - The ∞-category of spaces `spaces.{u}` is both locally Cartesian closed and Cartesian closed
     (`spaces_locallyCartesianClosed_and_cartesianClosed`).
   - The 0-topos `nerve Bool` and the locale `nerve (Opens Bool)` are both locally Cartesian closed
     and Cartesian closed (`bool_locallyCartesianClosed_and_cartesianClosed`,
     `opens_bool_locallyCartesianClosed_and_cartesianClosed`).
2. **Negative control 1 (Non-distributive complete lattice `DiamondM3`)**:
   - The 5-element diamond lattice `DiamondM3 = {⊥, a, b, c, ⊤}` has a nerve admitting pullbacks
     (`IsCartesianFibration (arrowEndpoint (nerve DiamondM3) 1)`), a final object (`⊤`), and all
     small colimits, yet `¬ IsCartesianClosed (nerve DiamondM3)`,
     `¬ IsLocallyCartesianClosed (nerve DiamondM3)`, and
     `¬ HasUniversalSmallColimits (nerve DiamondM3)`.
3. **Boundary contrast (`SmallPreord` — Cartesian closed + pullbacks, NOT locally Cartesian closed)**:
   - The ordinary 1-category `SmallPreord` of small preorders and monotone maps (hom-lifted to
     `Type 1` so `Category.{1, 1} SmallPreord`) has a nerve that admits pullbacks
     (`IsCartesianFibration (arrowEndpoint (nerve SmallPreord) 1)`) and is Cartesian closed
     (`IsCartesianClosed (nerve SmallPreord)`), yet is **not** locally Cartesian closed
     (`¬ IsLocallyCartesianClosed (nerve SmallPreord)`), witnessed by pullback along
     `i : {0 ≤ 2} ↪ {0 ≤ 1 ≤ 2}` failing to preserve the colimit `{0 ≤ 1} ⊔_{{1}} {1 ≤ 2} = {0 ≤ 1 ≤ 2}`
     and hence failing to admit an ordinary right adjoint.
-/

open CategoryTheory Opposite Order SSet TopologicalSpace
open scoped MonoidalCategory Simplicial
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open HigherToposTheory
open HigherToposTheory.ElementaryToposCartesianClosed

namespace HigherToposTheory.ElementaryToposCartesianClosedExamples

/-! ### 1. Positive witnesses -/

/-- `spaces.{u}` is both locally Cartesian closed and Cartesian closed. -/
theorem spaces_locallyCartesianClosed_and_cartesianClosed :
    IsLocallyCartesianClosed spaces.{u} ∧ IsCartesianClosed spaces.{u} :=
  ⟨spaces_isLocallyCartesianClosed, spaces_isCartesianClosed⟩

/-- `nerve Bool` is both locally Cartesian closed and Cartesian closed. -/
theorem bool_locallyCartesianClosed_and_cartesianClosed :
    IsLocallyCartesianClosed (nerve Bool) ∧ IsCartesianClosed (nerve Bool) :=
  ⟨isLocallyCartesianClosed_nerve_iff_isLocale.2 (Order.Frame.isLocale Bool),
   isCartesianClosed_nerve_iff_isLocale.2 (Order.Frame.isLocale Bool)⟩

/-- `nerve (Opens Bool)` is both locally Cartesian closed and Cartesian closed. -/
theorem opens_bool_locallyCartesianClosed_and_cartesianClosed :
    IsLocallyCartesianClosed (nerve (Opens Bool)) ∧ IsCartesianClosed (nerve (Opens Bool)) :=
  ⟨isLocallyCartesianClosed_nerve_iff_isLocale.2 (isLocale_opens Bool),
   isCartesianClosed_nerve_iff_isLocale.2 (isLocale_opens Bool)⟩

/-! ### 2. Negative control 1: Non-distributive diamond complete lattice `DiamondM3` -/

/-- The 5-element non-distributive diamond lattice `M₃ = {⊥, a, b, c, ⊤}`. -/
inductive DiamondM3 : Type where
  | bot
  | a
  | b
  | c
  | top
  deriving DecidableEq

namespace DiamondM3

def le (x y : DiamondM3) : Prop :=
  match x, y with
  | bot, _ => True
  | _, top => True
  | a, a => True
  | b, b => True
  | c, c => True
  | _, _ => False

local instance : DecidableRel le := fun x y ↦ by cases x <;> cases y <;> unfold le <;> infer_instance

def supFn (x y : DiamondM3) : DiamondM3 :=
  match x, y with
  | bot, y => y
  | x, bot => x
  | a, a => a
  | b, b => b
  | c, c => c
  | _, _ => top

def infFn (x y : DiamondM3) : DiamondM3 :=
  match x, y with
  | top, y => y
  | x, top => x
  | a, a => a
  | b, b => b
  | c, c => c
  | _, _ => bot

noncomputable def sSupFn (s : Set DiamondM3) : DiamondM3 :=
  open scoped Classical in
  if top ∈ s then top
  else if a ∈ s ∧ b ∈ s then top
  else if a ∈ s ∧ c ∈ s then top
  else if b ∈ s ∧ c ∈ s then top
  else if a ∈ s then a
  else if b ∈ s then b
  else if c ∈ s then c
  else bot

noncomputable def sInfFn (s : Set DiamondM3) : DiamondM3 :=
  open scoped Classical in
  if bot ∈ s then bot
  else if a ∈ s ∧ b ∈ s then bot
  else if a ∈ s ∧ c ∈ s then bot
  else if b ∈ s ∧ c ∈ s then bot
  else if a ∈ s then a
  else if b ∈ s then b
  else if c ∈ s then c
  else top

noncomputable local instance instCompleteLattice : CompleteLattice DiamondM3 where
  le := le
  le_refl x := by cases x <;> decide
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp [le] at hxy hyz ⊢
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp [le] at hxy hyx ⊢
  sup := supFn
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z hxz hyz := by cases x <;> cases y <;> cases z <;> simp [le, supFn] at hxz hyz ⊢
  inf := infFn
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z hxy hxz := by cases x <;> cases y <;> cases z <;> simp [le, infFn] at hxy hxz ⊢
  top := top
  le_top x := by cases x <;> decide
  bot := bot
  bot_le x := by cases x <;> decide
  sSup := sSupFn
  isLUB_sSup s := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · cases x <;> dsimp only [sSupFn] <;> split_ifs <;> simp_all [le]
    · cases y <;> dsimp only [sSupFn] <;> split_ifs <;>
        first
        | decide
        | (have h1 := hy ‹_›; simp [le] at h1)
        | (rcases ‹_ ∧ _› with ⟨h1, h2⟩; have h1' := hy h1; have h2' := hy h2; simp [le] at h1' h2')
  sInf := sInfFn
  isGLB_sInf s := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · cases x <;> dsimp only [sInfFn] <;> split_ifs <;> simp_all [le]
    · cases y <;> dsimp only [sInfFn] <;> split_ifs <;>
        first
        | decide
        | (have h1 := hy ‹_›; simp [le] at h1)
        | (rcases ‹_ ∧ _› with ⟨h1, h2⟩; have h1' := hy h1; have h2' := hy h2; simp [le] at h1' h2')

theorem not_isLocale : ¬ IsLocale DiamondM3 := by
  rw [isLocale_iff_sSup_inf_eq]
  intro hDist
  have h := hDist ({a, b} : Set DiamondM3) c
  have hLHS : sSup ((· ⊓ c) '' ({a, b} : Set DiamondM3)) = bot := by
    have hImg : (· ⊓ c) '' ({a, b} : Set DiamondM3) = {bot} := by
      ext x
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, rfl | rfl, rfl⟩ <;> rfl
      · rintro rfl; exact ⟨a, Or.inl rfl, rfl⟩
    rw [hImg, sSup_singleton]
  have hRHS : sSup ({a, b} : Set DiamondM3) ⊓ c = c := by
    rw [sSup_pair]
    rfl
  rw [hLHS, hRHS] at h
  cases h

/-- `nerve DiamondM3` admits pullbacks, a final object, and all small colimits, yet is neither
Cartesian closed nor locally Cartesian closed, and its small colimits are not universal. -/
theorem diamondM3_pullbacks_final_not_cartesianClosed :
    IsCartesianFibration (arrowEndpoint (nerve DiamondM3) 1) ∧
      IsFinal (nerve DiamondM3) (nerveEquiv.symm (⊤ : DiamondM3)) ∧
      HasSmallColimits (nerve DiamondM3) ∧
      ¬ IsCartesianClosed (nerve DiamondM3) ∧
      ¬ IsLocallyCartesianClosed (nerve DiamondM3) ∧
      ¬ HasUniversalSmallColimits (nerve DiamondM3) := by
  refine ⟨isCartesianFibration_arrowTarget_nerve_completeLattice DiamondM3,
    isFinal_top_nerve_completeLattice DiamondM3,
    hasSmallColimits_nerve_iff.2 (fun s ↦ ⟨sSup s, isLUB_sSup s⟩),
    fun hCC ↦ not_isLocale (isCartesianClosed_nerve_iff_isLocale.1 hCC),
    fun hLCC ↦ not_isLocale (isLocallyCartesianClosed_nerve_iff_isLocale.1 hLCC),
    fun hUniv ↦ not_isLocale ((hasUniversalSmallColimits_nerve_iff_isLocale
      (fun s ↦ ⟨sSup s, isLUB_sSup s⟩)).1 hUniv)⟩

end DiamondM3

/-! ### 3. Boundary contrast: `SmallPreord` is Cartesian closed with pullbacks, not locally Cartesian closed -/

/-- Small preorders in `Type 0`, packaged as a `Category.{1, 1}` via hom-lifting to `Type 1`. -/
structure SmallPreord : Type 1 where
  carrier : Type 0
  instPreorder : Preorder carrier

namespace SmallPreord

local instance instPreorderCarrier (X : SmallPreord) : Preorder X.carrier := X.instPreorder

local instance instCategory : Category.{1, 1} SmallPreord where
  Hom X Y := ULift.{1} (X.carrier →o Y.carrier)
  id _ := ULift.up (OrderHom.id)
  comp f g := ULift.up (g.down.comp f.down)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private theorem hom_ext {X Y : SmallPreord} {f g : X ⟶ Y} (h : ∀ x, f.down x = g.down x) :
    f = g :=
  ULift.ext (OrderHom.ext _ _ (funext h))

/-- Pullback of two morphisms `a.hom : a.left ⟶ a.right` and `f : R ⟶ a.right` in `SmallPreord`. -/
private abbrev pbObj (a : Arrow SmallPreord) {R : SmallPreord} (f : R ⟶ a.right) : SmallPreord where
  carrier := { p : a.left.carrier × R.carrier // a.hom.down p.1 = f.down p.2 }
  instPreorder := Subtype.preorder _

local instance instArrowRightFibered : (Arrow.rightFunc : Arrow SmallPreord ⥤ SmallPreord).IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun a R f ↦ ?_
  let P := pbObj a f
  let b : Arrow SmallPreord := CategoryTheory.Arrow.mk
    (ULift.up ⟨fun p : P.carrier ↦ p.1.2, fun _ _ h ↦ h.2⟩ : P ⟶ R)
  let φ : b ⟶ a := CategoryTheory.Arrow.homMk
    (ULift.up ⟨fun p : P.carrier ↦ p.1.1, fun _ _ h ↦ h.1⟩ : P ⟶ a.left) f
    (hom_ext fun p ↦ p.2)
  refine ⟨b, φ,
    { toIsHomLift := IsHomLift.of_fac Arrow.rightFunc f φ rfl rfl (by simp [φ])
      universal_property' := fun {c} g τ hτ ↦ ?_ }⟩
  have hτR : τ.right = g ≫ f := by
    simpa using (IsHomLift.fac Arrow.rightFunc (g ≫ f) τ).symm
  have hw : ∀ x : c.left.carrier, a.hom.down (τ.left.down x) = f.down (g.down (c.hom.down x)) := by
    intro x
    have h1 := congrArg (fun (k : c.left ⟶ a.right) ↦ k.down x) τ.w
    have h2 := congrArg (fun (k : c.right ⟶ a.right) ↦ k.down (c.hom.down x)) hτR
    exact h1.trans h2
  let χL : c.left ⟶ P := ULift.up
    { toFun := fun x ↦ ⟨(τ.left.down x, g.down (c.hom.down x)), hw x⟩
      monotone' := fun x y hxy ↦ ⟨τ.left.down.monotone hxy, g.down.monotone (c.hom.down.monotone hxy)⟩ }
  let χ : c ⟶ b := CategoryTheory.Arrow.homMk χL g (hom_ext fun _ ↦ rfl)
  refine ⟨χ, ⟨IsHomLift.of_fac Arrow.rightFunc g χ rfl rfl (by simp [χ]), ?_⟩, ?_⟩
  · ext
    · exact hom_ext fun _ ↦ rfl
    · exact hτR.symm
  · rintro ψ ⟨hψLift, hψComp⟩
    have hψR : ψ.right = g := by
      simpa using (IsHomLift.fac Arrow.rightFunc g ψ).symm
    ext
    · apply hom_ext
      intro x
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun (k : c ⟶ a) ↦ k.left.down x) hψComp
      · have h1 := congrArg (fun (k : c.left ⟶ R) ↦ k.down x) ψ.w
        have h2 := congrArg (fun (k : c.right ⟶ R) ↦ k.down (c.hom.down x)) hψR
        exact h1.trans h2
    · exact hψR

private abbrev termObj : SmallPreord where
  carrier := PUnit
  instPreorder := inferInstance

private def isTerminal_termObj : Limits.IsTerminal termObj :=
  Limits.IsTerminal.ofUniqueHom
    (fun _ ↦ ULift.up ⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ le_rfl⟩)
    (fun _ _ ↦ hom_ext fun _ ↦ rfl)

private abbrev prodObj (X Y : SmallPreord) : SmallPreord where
  carrier := X.carrier × Y.carrier
  instPreorder := inferInstance

private def prodFunctor (X : SmallPreord) : SmallPreord ⥤ Over X where
  obj Y := Over.mk (ULift.up ⟨Prod.fst, fun _ _ h ↦ h.1⟩ : prodObj X Y ⟶ X)
  map f := Over.homMk
    (ULift.up ⟨fun p ↦ (p.1, f.down p.2), fun _ _ h ↦ ⟨h.1, f.down.monotone h.2⟩⟩)
    (hom_ext fun _ ↦ rfl)
  map_id _ := by ext; exact hom_ext fun _ ↦ rfl
  map_comp _ _ := by ext; exact hom_ext fun _ ↦ rfl

private def overForgetAdjProd (X : SmallPreord) : Over.forget X ⊣ prodFunctor X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A Y ↦
        { toFun := fun f ↦ Over.homMk
            (ULift.up ⟨fun a ↦ (A.hom.down a, f.down a),
              fun _ _ h ↦ ⟨A.hom.down.monotone h, f.down.monotone h⟩⟩)
            (hom_ext fun _ ↦ rfl)
          invFun := fun g ↦ ULift.up ⟨fun a ↦ (g.left.down a).2,
            fun _ _ h ↦ (g.left.down.monotone h).2⟩
          left_inv := fun _ ↦ hom_ext fun _ ↦ rfl
          right_inv := fun g ↦ by
            ext
            apply hom_ext
            intro a
            apply Prod.ext
            · exact (congrArg (fun (k : A.left ⟶ X) ↦ k.down a) g.w).symm
            · rfl } }

private abbrev expObj (X Z : SmallPreord) : SmallPreord where
  carrier := X.carrier →o Z.carrier
  instPreorder := inferInstance

private abbrev expFunctor (X : SmallPreord) : SmallPreord ⥤ SmallPreord where
  obj Z := expObj X Z
  map f := ULift.up ⟨fun u ↦ f.down.comp u, fun _ _ huv x ↦ f.down.monotone (huv x)⟩
  map_id _ := hom_ext fun _ ↦ rfl
  map_comp _ _ := hom_ext fun _ ↦ rfl

private def prodAdjExp (X : SmallPreord) : prodFunctor X ⋙ Over.forget X ⊣ expFunctor X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y Z ↦
        { toFun := fun f ↦ ULift.up
            { toFun := fun y ↦
                { toFun := fun x ↦ f.down (x, y)
                  monotone' := fun _ _ hx ↦ f.down.monotone ⟨hx, le_rfl⟩ }
              monotone' := fun _ _ hy x ↦ f.down.monotone ⟨le_rfl, hy⟩ }
          invFun := fun g ↦ ULift.up
            { toFun := fun p ↦ (g.down p.2) p.1
              monotone' := fun p q hpq ↦
                (g.down.monotone hpq.2 p.1).trans ((g.down q.2).monotone hpq.1) }
          left_inv := fun _ ↦ hom_ext fun _ ↦ rfl
          right_inv := fun _ ↦ hom_ext fun _ ↦ OrderHom.ext _ _ rfl } }

/-- `nerve SmallPreord` admits pullbacks and is Cartesian closed. -/
theorem pullbacks_and_isCartesianClosed :
    IsCartesianFibration (arrowEndpoint (nerve SmallPreord) 1) ∧
      IsCartesianClosed (nerve SmallPreord) :=
  ⟨isCartesianFibration_arrowTarget_nerve_of_isFibered SmallPreord,
   isCartesianClosed_nerve_of_adjunctions isTerminal_termObj
     prodFunctor overForgetAdjProd expFunctor prodAdjExp⟩

private abbrev objFin2 : SmallPreord := ⟨Fin 2, inferInstance⟩
private abbrev objFin3 : SmallPreord := ⟨Fin 3, inferInstance⟩

private inductive DiscFin2 : Type 0 where
  | zero
  | one
  deriving DecidableEq

local instance instPreorderDiscFin2 : Preorder DiscFin2 where
  le := Eq
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  lt_iff_le_not_ge _ _ := by simp [eq_comm]

private abbrev objDiscFin2 : SmallPreord := ⟨DiscFin2, instPreorderDiscFin2⟩

private def incl02 : objFin2 ⟶ objFin3 :=
  ULift.up
    { toFun := fun k : Fin 2 ↦ if k = 0 then (0 : Fin 3) else 2
      monotone' := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢ }

private def pullbackIncl02 : Over objFin3 ⥤ Over objFin2 where
  obj A := Over.mk
    (ULift.up ⟨fun p : (pbObj (CategoryTheory.Arrow.mk A.hom) incl02).carrier ↦ p.1.2,
      fun _ _ h ↦ h.2⟩ : pbObj (CategoryTheory.Arrow.mk A.hom) incl02 ⟶ objFin2)
  map {A B} α := Over.homMk
    (ULift.up
      { toFun := fun p ↦ ⟨(α.left.down p.1.1, p.1.2), by
          have hw := congrArg (fun (k : A.left ⟶ objFin3) ↦ k.down p.1.1) α.w
          exact hw.trans p.2⟩
        monotone' := fun _ _ h ↦ ⟨α.left.down.monotone h.1, h.2⟩ })
    (hom_ext fun _ ↦ rfl)
  map_id _ := by ext; exact hom_ext fun _ ↦ rfl
  map_comp _ _ := by ext; exact hom_ext fun _ ↦ rfl

private def overMapAdjPullbackIncl02 : Over.map incl02 ⊣ pullbackIncl02 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A B ↦
        { toFun := fun α ↦ Over.homMk
            (ULift.up
              { toFun := fun a ↦ ⟨(α.left.down a, A.hom.down a),
                  congrArg (fun (k : A.left ⟶ objFin3) ↦ k.down a) α.w⟩
                monotone' := fun _ _ h ↦ ⟨α.left.down.monotone h, A.hom.down.monotone h⟩ })
            (hom_ext fun _ ↦ rfl)
          invFun := fun β ↦ Over.homMk
            (ULift.up ⟨fun a ↦ (β.left.down a).1.1, fun _ _ h ↦ (β.left.down.monotone h).1⟩)
            (hom_ext fun a ↦ by
              have h1 := (β.left.down a).2
              have h2 := congrArg (fun (k : A.left ⟶ objFin2) ↦ k.down a) β.w
              exact h1.trans (congrArg incl02.down h2))
          left_inv := fun _ ↦ by ext; exact hom_ext fun _ ↦ rfl
          right_inv := fun β ↦ by
            ext
            apply hom_ext
            intro a
            apply Subtype.ext
            apply Prod.ext
            · rfl
            · exact (congrArg (fun (k : A.left ⟶ objFin2) ↦ k.down a) β.w).symm } }

/-- `nerve SmallPreord` is NOT locally Cartesian closed: pullback along `incl02 : {0 ≤ 2} ↪ {0 ≤ 1 ≤ 2}`
has no right adjoint in `Cat`. -/
theorem not_isLocallyCartesianClosed : ¬ IsLocallyCartesianClosed (nerve SmallPreord) := by
  intro hLCC
  obtain ⟨Q, ⟨adjQ⟩⟩ :=
    exists_ordinary_rightAdjoint_overPullback_of_isLocallyCartesianClosed
      hLCC incl02 overMapAdjPullbackIncl02
  let toFin2 : DiscFin2 → Fin 2 := fun d ↦ match d with
    | .zero => 0
    | .one => 1
  let Z : Over objFin2 := Over.mk
    (ULift.up { toFun := toFin2, monotone' := fun _ _ h ↦ h ▸ le_rfl } : objDiscFin2 ⟶ objFin2)
  let A01 : Over objFin3 := Over.mk
    (ULift.up { toFun := fun k : Fin 2 ↦ if k = 0 then (0 : Fin 3) else 1
                monotone' := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢ } :
      objFin2 ⟶ objFin3)
  let A12 : Over objFin3 := Over.mk
    (ULift.up { toFun := fun k : Fin 2 ↦ if k = 0 then (1 : Fin 3) else 2
                monotone' := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢ } :
      objFin2 ⟶ objFin3)
  let A1 : Over objFin3 := Over.mk
    (ULift.up { toFun := fun _ : PUnit ↦ (1 : Fin 3)
                monotone' := fun _ _ _ ↦ le_rfl } : termObj ⟶ objFin3)
  let u01 : pullbackIncl02.obj A01 ⟶ Z := Over.homMk
    (ULift.up { toFun := fun _ ↦ DiscFin2.zero, monotone' := fun _ _ _ ↦ rfl })
    (hom_ext fun p ↦ by
      rcases p with ⟨⟨a, b⟩, h⟩
      change Fin 2 at a
      fin_cases a <;> fin_cases b <;> first | rfl | exact nomatch h)
  let u12 : pullbackIncl02.obj A12 ⟶ Z := Over.homMk
    (ULift.up { toFun := fun _ ↦ DiscFin2.one, monotone' := fun _ _ _ ↦ rfl })
    (hom_ext fun p ↦ by
      rcases p with ⟨⟨a, b⟩, h⟩
      change Fin 2 at a
      fin_cases a <;> fin_cases b <;> first | rfl | exact nomatch h)
  let φ01 : A01 ⟶ Q.obj Z := adjQ.homEquiv A01 Z u01
  let φ12 : A12 ⟶ Q.obj Z := adjQ.homEquiv A12 Z u12
  let j0 : A1 ⟶ A01 := Over.homMk
    (ULift.up { toFun := fun _ ↦ (1 : Fin 2), monotone' := fun _ _ _ ↦ le_rfl })
    (hom_ext fun _ ↦ rfl)
  let j1 : A1 ⟶ A12 := Over.homMk
    (ULift.up { toFun := fun _ ↦ (0 : Fin 2), monotone' := fun _ _ _ ↦ le_rfl })
    (hom_ext fun _ ↦ rfl)
  have hEmpty : pullbackIncl02.map j0 ≫ u01 = pullbackIncl02.map j1 ≫ u12 := by
    ext
    apply hom_ext
    intro p
    rcases p with ⟨⟨_, b⟩, h⟩
    fin_cases b <;> exact nomatch h
  have hGlue : j0 ≫ φ01 = j1 ≫ φ12 := by
    have h1 := adjQ.homEquiv_naturality_left j0 u01
    have h2 := adjQ.homEquiv_naturality_left j1 u12
    rw [← h1, ← h2, hEmpty]
  let f01 : objFin2 ⟶ (Q.obj Z).left := φ01.left
  let f12 : objFin2 ⟶ (Q.obj Z).left := φ12.left
  have hMid : f01.down (1 : Fin 2) = f12.down (0 : Fin 2) :=
    congrArg (fun (k : A1 ⟶ Q.obj Z) ↦ k.left.down PUnit.unit) hGlue
  let id3 : Over objFin3 := Over.mk (𝟙 objFin3)
  let ψMap : objFin3 ⟶ (Q.obj Z).left := ULift.up
    { toFun := fun k ↦ match k with
        | ⟨0, _⟩ => f01.down (0 : Fin 2)
        | ⟨1, _⟩ => f01.down (1 : Fin 2)
        | ⟨2, _⟩ => f12.down (1 : Fin 2)
      monotone' := fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · exact le_rfl
        · exact f01.down.monotone (by decide : (0 : Fin 2) ≤ 1)
        · exact (f01.down.monotone (by decide : (0 : Fin 2) ≤ 1)).trans
            (hMid ▸ f12.down.monotone (by decide : (0 : Fin 2) ≤ 1))
        · exact absurd hab (by decide)
        · exact le_rfl
        · exact hMid ▸ f12.down.monotone (by decide : (0 : Fin 2) ≤ 1)
        · exact absurd hab (by decide)
        · exact absurd hab (by decide)
        · exact le_rfl }
  let ψ : id3 ⟶ Q.obj Z := Over.homMk ψMap (hom_ext fun k ↦ by
    change Fin 3 at k
    fin_cases k
    · exact congrArg (fun (m : objFin2 ⟶ objFin3) ↦ m.down (0 : Fin 2)) φ01.w
    · exact congrArg (fun (m : objFin2 ⟶ objFin3) ↦ m.down (1 : Fin 2)) φ01.w
    · exact congrArg (fun (m : objFin2 ⟶ objFin3) ↦ m.down (1 : Fin 2)) φ12.w)
  let k01 : A01 ⟶ id3 := Over.homMk A01.hom (hom_ext fun _ ↦ rfl)
  let k12 : A12 ⟶ id3 := Over.homMk A12.hom (hom_ext fun _ ↦ rfl)
  have hk01 : k01 ≫ ψ = φ01 := by
    ext
    apply hom_ext
    intro i
    change Fin 2 at i
    fin_cases i <;> rfl
  have hk12 : k12 ≫ ψ = φ12 := by
    ext
    apply hom_ext
    intro i
    change Fin 2 at i
    fin_cases i
    · exact hMid
    · rfl
  let v : pullbackIncl02.obj id3 ⟶ Z := (adjQ.homEquiv id3 Z).symm ψ
  have hv01 : pullbackIncl02.map k01 ≫ v = u01 := by
    have hnat := adjQ.homEquiv_naturality_left_symm k01 ψ
    rw [← hnat, hk01]
    exact (adjQ.homEquiv A01 Z).left_inv u01
  have hv12 : pullbackIncl02.map k12 ≫ v = u12 := by
    have hnat := adjQ.homEquiv_naturality_left_symm k12 ψ
    rw [← hnat, hk12]
    exact (adjQ.homEquiv A12 Z).left_inv u12
  let p0 : (pullbackIncl02.obj id3).left.carrier := ⟨((0 : Fin 3), (0 : Fin 2)), rfl⟩
  let p2 : (pullbackIncl02.obj id3).left.carrier := ⟨((2 : Fin 3), (1 : Fin 2)), rfl⟩
  have hp0 : v.left.down p0 = DiscFin2.zero :=
    congrArg (fun (m : pullbackIncl02.obj A01 ⟶ Z) ↦ m.left.down ⟨((0 : Fin 2), (0 : Fin 2)), rfl⟩)
      hv01
  have hp2 : v.left.down p2 = DiscFin2.one :=
    congrArg (fun (m : pullbackIncl02.obj A12 ⟶ Z) ↦ m.left.down ⟨((1 : Fin 2), (1 : Fin 2)), rfl⟩)
      hv12
  have hLe : p0 ≤ p2 := ⟨(by decide : (0 : Fin 3) ≤ 2), (by decide : (0 : Fin 2) ≤ 1)⟩
  have hEq : v.left.down p0 = v.left.down p2 := v.left.down.monotone hLe
  rw [hp0, hp2] at hEq
  cases hEq

/-- Combined boundary witness: `nerve SmallPreord` admits pullbacks and is Cartesian closed, yet is
NOT locally Cartesian closed. -/
theorem boundary_cartesianClosed_not_locallyCartesianClosed :
    IsCartesianFibration (arrowEndpoint (nerve SmallPreord) 1) ∧
      IsCartesianClosed (nerve SmallPreord) ∧
      ¬ IsLocallyCartesianClosed (nerve SmallPreord) :=
  ⟨pullbacks_and_isCartesianClosed.1, pullbacks_and_isCartesianClosed.2,
   not_isLocallyCartesianClosed⟩

end SmallPreord

end HigherToposTheory.ElementaryToposCartesianClosedExamples
