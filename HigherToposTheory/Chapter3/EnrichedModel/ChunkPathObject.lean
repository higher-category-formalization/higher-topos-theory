module

public import HigherToposTheory.Chapter3.EnrichedModel.ChunkPathCategory
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedFibrations
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomLimits
public import HigherToposTheory.Chapter1.CofibrantPushoutWeakEquivalence
public import Mathlib.AlgebraicTopology.ModelCategory.PathObject
import all HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import Mathlib.AlgebraicTopology.ModelCategory.Opposite

/-!
# The path object of a chunk

[HTT Theorem A.3.4.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=904), April 9, 2017,
printed pp. 886–888. Let `S` be an excellent model category, `A` a combinatorial `S`-enriched
model category and `U` a chunk of `A`. The functors `π, π' : P(U) → U°` and `τ : U° → P(U)` of
Notation A.3.4.7 make `P(U)` a path object for `U°` in `Cat_S`: `τ` is a weak equivalence and
`π × π'` is a fibration.

The proof is the printed one.

* `π` is fully faithful (`weakEquivalence_pathLeft_map`). The map
  `Map_P(φ, φ') → Map(X, X')` is a base change of the weak equivalence
  `Map(B, B') × Map(C, C') → Map(X, B') × Map(X, C')` between fibrant objects along the
  fibration `Map(X, X') → Map(X, B') × Map(X, C')`, so it is a weak equivalence by the dual of
  HTT Lemma A.2.4.3 (`weakEquivalence_of_isPullback_of_fibrant`). The printed proof cites
  Proposition A.2.4.4 for the same square; the dual of A.2.4.3 is the case of that proposition
  which is used. Two-out-of-three in the square formed with `Map(X, B')` concludes.
* Since `τ` is a section of `π`, both are weak equivalences of `S`-enriched categories.
* `π × π'` is a fibration by Theorem A.3.2.24 (2): its target is fibrant, its maps of mapping
  objects are base changes of `Map(X, X') → Map(X, B' × C')`, and an equivalence
  `(f, g) : (B, C) → (B', C')` lifts to the map `X → X'` of the factorization
  `X → X' → B' × C'` of A.3.4.1(a). That map is an equivalence of `P(U)` because `π` is fully
  faithful.

The binary product `U° × U°` of `Cat_S` is compared with the explicit strict limit of
`EnrichedHomLimits`, whose objects are pairs and whose mapping objects are products.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra Opposite

universe w u a b d u₁ v₁

namespace HigherToposTheory

/-! ### The dual of HTT Lemma A.2.4.3 -/

section Pullbacks

variable {C : Type u} [Category.{w} C] [ModelCategory C]

private theorem isCofibrant_op_of_isFibrant (T : C) [IsFibrant T] : IsCofibrant (op T) :=
  (isCofibrant_iff_of_isInitial (terminal.from T).op terminalIsTerminal.op).2
    ((cofibration_op_iff (terminal.from T)).2 inferInstance)

/-- **The dual of HTT Lemma A.2.4.3.** In a pullback of a weak equivalence between fibrant
objects along a fibration, the induced map is a weak equivalence. -/
theorem weakEquivalence_of_isPullback_of_fibrant {P X B Y : C}
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsPullback a b p q) [IsFibrant Y] [IsFibrant B] [Fibration p] [WeakEquivalence q] :
    WeakEquivalence a := by
  have := isCofibrant_op_of_isFibrant Y
  have := isCofibrant_op_of_isFibrant B
  have : Cofibration p.op := (cofibration_op_iff p).2 inferInstance
  have : WeakEquivalence q.op := (weakEquivalences_op_iff q).2 inferInstance
  have := weakEquivalence_of_isPushout_of_cofibrant sq.flip.op
  exact (weakEquivalences_op_iff a).1 this

private theorem isPullback_prodMap_id_left {X X' : C} (f : X ⟶ X') (Y : C) :
    IsPullback (prod.map f (𝟙 Y)) prod.fst prod.fst f :=
  IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _
    (fun s ↦ prod.lift s.snd (s.fst ≫ prod.snd))
    (fun s ↦ by
      apply prod.hom_ext
      · simp [s.condition]
      · simp)
    (fun s ↦ by simp)
    (fun s m h₁ h₂ ↦ by
      apply prod.hom_ext
      · simpa using h₂
      · simpa using congrArg (· ≫ prod.snd) h₁))

private theorem isPullback_prodMap_id_right (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    IsPullback (prod.map (𝟙 X) g) prod.snd prod.snd g :=
  IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _
    (fun s ↦ prod.lift (s.fst ≫ prod.fst) s.snd)
    (fun s ↦ by
      apply prod.hom_ext
      · simp
      · simp [s.condition])
    (fun s ↦ by simp)
    (fun s m h₁ h₂ ↦ by
      apply prod.hom_ext
      · simpa using congrArg (· ≫ prod.fst) h₁
      · simpa using h₂))

/-- A product of two weak equivalences between fibrant objects is a weak equivalence. -/
theorem weakEquivalence_prodMap {X X' Y Y' : C} [IsFibrant X] [IsFibrant X'] [IsFibrant Y]
    [IsFibrant Y'] (f : X ⟶ X') (g : Y ⟶ Y') [WeakEquivalence f] [WeakEquivalence g] :
    WeakEquivalence (prod.map f g) := by
  have : WeakEquivalence (prod.map f (𝟙 Y)) :=
    weakEquivalence_of_isPullback_of_fibrant (isPullback_prodMap_id_left f Y)
  have : WeakEquivalence (prod.map (𝟙 X') g) :=
    weakEquivalence_of_isPullback_of_fibrant (isPullback_prodMap_id_right X' g)
  have e : prod.map f (𝟙 Y) ≫ prod.map (𝟙 X') g = prod.map f g := by
    rw [prod.map_map, Category.id_comp, Category.comp_id]
  rw [← e]
  infer_instance

theorem isFibrant_prod (X Y : C) [IsFibrant X] [IsFibrant Y] : IsFibrant (X ⨯ Y) :=
  isFibrant_of_fibration (prod.fst : X ⨯ Y ⟶ X)

end Pullbacks

/-! ### Mapping objects of an enriched model category -/

namespace EnrichedModelTensors

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [ModelCategory S]
  {A : Type a} [Category.{b} A] [ModelCategory A] [EnrichedOrdinaryCategory S A]
  (M : EnrichedModelTensors S A)

include M

/-- `Map(X, -)` preserves fibrations for a cofibrant `X`. -/
theorem fibration_eHomWhiskerLeft (X : A) [IsCofibrant X] {Y Z : A} (p : Y ⟶ Z) [Fibration p] :
    Fibration (eHomWhiskerLeft S X p) := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro K L j hj
  exact ((M.tensorHom X).hasLiftingProperty_iff j p).1
    (MorphismProperty.hasLiftingProperty_of_wfs (W₁ := trivialCofibrations A) _ _
      ((M.tensorHomQuillen X).map_trivialCofibration j hj) (mem_fibrations p))

/-- `Map(X, -)` preserves weak equivalences between fibrant objects for a cofibrant `X`. -/
theorem weakEquivalence_eHomWhiskerLeft (X : A) [IsCofibrant X] {Y Z : A} [IsFibrant Y]
    [IsFibrant Z] (f : Y ⟶ Z) [WeakEquivalence f] : WeakEquivalence (eHomWhiskerLeft S X f) :=
  (M.tensorHomQuillen X).map_fibrant_weakEquivalence f

/-- `Map(-, Y)` sends weak equivalences between cofibrant objects to weak equivalences for a
fibrant `Y`. -/
theorem weakEquivalence_eHomWhiskerRight {X X' : A} [IsCofibrant X] [IsCofibrant X']
    (f : X ⟶ X') [WeakEquivalence f] (Y : A) [IsFibrant Y] :
    WeakEquivalence (eHomWhiskerRight S f Y) :=
  precomposition_weakEquivalence M f

end EnrichedModelTensors

namespace EnrichedModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] enrichedCategory

/-! ### Isomorphisms in the homotopy category of `U°` -/

section Reflection

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [ModelCategory S]
  [(weakEquivalences S).IsMonoidal]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)
local notation "L" => homotopyBase S

variable (S) in
/-- The class in the homotopy category of `P°` of a map between bifibrant objects. -/
private def classOf {P : ObjectProperty A} {X Y : (bifibrantPart P).FullSubcategory}
    (f : X.obj ⟶ Y.obj) : localizedBifibrantObject S P X ⟶ localizedBifibrantObject S P Y :=
  ForgetEnrichment.homOf (localizedBase S)
    (Functor.LaxMonoidal.ε (L) ≫ (L).map (eHomEquiv S (C := A) f))

private theorem classOf_id {P : ObjectProperty A} (X : (bifibrantPart P).FullSubcategory) :
    classOf S (𝟙 X.obj) = 𝟙 (localizedBifibrantObject S P X) := by
  rw [classOf, eHomEquiv_id]
  exact ForgetEnrichment.homOf_eId (localizedBase S)
    (C := TransportEnrichment (L) ((bifibrantPart P).FullSubcategory)) X

private theorem classOf_comp {P : ObjectProperty A} {X Y Z : (bifibrantPart P).FullSubcategory}
    (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    classOf S (f ≫ g) = classOf S (P := P) f ≫ classOf S (P := P) g := by
  let F := L
  let ε := Functor.LaxMonoidal.ε F
  change ε ≫ F.map (eHomEquiv S (f ≫ g)) =
    ((λ_ (𝟙_ (localizedBase S))).inv ≫
      ((ε ≫ F.map (eHomEquiv S f)) ⊗ₘ (ε ≫ F.map (eHomEquiv S g)))) ≫
      (Functor.LaxMonoidal.μ F _ _ ≫ F.map (eComp S X.obj Y.obj Z.obj))
  rw [eHomEquiv_comp, F.map_comp, F.map_comp, ← Category.assoc]
  rw [← Functor.LaxMonoidal.left_unitality_inv, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, ← Functor.LaxMonoidal.μ_natural_assoc,
    leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, tensorHom_comp_tensorHom_assoc]

private theorem classOf_surjective (M : EnrichedModelTensors S A) [IsCofibrant (𝟙_ S)]
    {P : ObjectProperty A} (X Y : (bifibrantPart P).FullSubcategory)
    (k : localizedBifibrantObject S P X ⟶ localizedBifibrantObject S P Y) :
    ∃ f : X.obj ⟶ Y.obj, classOf S f = k := by
  let : IsCofibrant X.obj := X.property.2.1
  let : IsFibrant Y.obj := Y.property.2.2
  let ε := Functor.Monoidal.εIso (L)
  let k' : (Q[S]).obj (𝟙_ S) ⟶ (Q[S]).obj (X.obj ⟶[S] Y.obj) :=
    ε.inv ≫ ForgetEnrichment.homTo (localizedBase S) k
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization (Q[A]) X.obj Y.obj
    ((M.unitLocalizedHomEquiv X.obj Y.obj).symm k')
  refine ⟨f, ?_⟩
  have h₁ : (Q[S]).map (eHomEquiv S f) = k' := by
    rw [← M.unitLocalizedHomEquiv_map, hf, Equiv.apply_symm_apply]
  change ForgetEnrichment.homOf (localizedBase S) (ε.hom ≫ (Q[S]).map (eHomEquiv S f)) = k
  rw [h₁]
  change ForgetEnrichment.homOf (localizedBase S)
    (ε.hom ≫ ε.inv ≫ ForgetEnrichment.homTo (localizedBase S) k) = k
  rw [Iso.hom_inv_id_assoc]
  exact ForgetEnrichment.homOf_homTo (localizedBase S) k

private theorem map_eq_of_classOf_eq (M : EnrichedModelTensors S A) [IsCofibrant (𝟙_ S)]
    {P : ObjectProperty A} {X Y : (bifibrantPart P).FullSubcategory} {f g : X.obj ⟶ Y.obj}
    (h : classOf S (P := P) f = classOf S g) : (Q[A]).map f = (Q[A]).map g := by
  let : IsCofibrant X.obj := X.property.2.1
  let : IsFibrant Y.obj := Y.property.2.2
  have h' := congrArg (ForgetEnrichment.homTo (localizedBase S)) h
  simp only [classOf, ForgetEnrichment.homTo_homOf] at h'
  have h'' := (Iso.cancel_iso_hom_left (Functor.Monoidal.εIso (L)) _ _).1 h'
  apply (M.unitLocalizedHomEquiv X.obj Y.obj).injective
  rw [M.unitLocalizedHomEquiv_map, M.unitLocalizedHomEquiv_map]
  exact h''

/-- Two bifibrant objects of `P` which are isomorphic in the homotopy category of `P°` are
isomorphic in `hA`. -/
theorem nonempty_localizedIso_of_iso (M : EnrichedModelTensors S A) [IsCofibrant (𝟙_ S)]
    {P : ObjectProperty A} {X Y : (bifibrantPart P).FullSubcategory}
    (e : localizedBifibrantObject S P X ≅ localizedBifibrantObject S P Y) :
    Nonempty ((Q[A]).obj X.obj ≅ (Q[A]).obj Y.obj) := by
  obtain ⟨f, hf⟩ := classOf_surjective M X Y e.hom
  obtain ⟨g, hg⟩ := classOf_surjective M Y X e.inv
  refine ⟨⟨(Q[A]).map f, (Q[A]).map g, ?_, ?_⟩⟩
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact map_eq_of_classOf_eq M (by rw [classOf_comp, classOf_id, hf, hg, e.hom_inv_id])
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact map_eq_of_classOf_eq M (by rw [classOf_comp, classOf_id, hf, hg, e.inv_hom_id])


/-- A map between bifibrant objects of `P` whose class is an equivalence of `P°`, that is, an
isomorphism of the homotopy category of `P°`, is a weak equivalence. -/
theorem weakEquivalence_of_isEnrichedEquivalence (M : EnrichedModelTensors S A)
    [IsCofibrant (𝟙_ S)] {P : ObjectProperty A} {X Y : (bifibrantPart P).FullSubcategory}
    (f : X.obj ⟶ Y.obj)
    (hf : IsEnrichedEquivalence (homotopyBase S) (C := (bifibrantPart P).FullSubcategory)
      (x := X) (y := Y) (eHomEquiv S (C := A) f)) :
    WeakEquivalence f := by
  have : IsIso (classOf S (P := P) f) := hf
  obtain ⟨g, hg⟩ := classOf_surjective M Y X (inv (classOf S (P := P) f))
  apply (weakEquivalence_iff_localization_isIso f).2
  refine ⟨⟨(Q[A]).map g, ?_, ?_⟩⟩
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact map_eq_of_classOf_eq M (by rw [classOf_comp, classOf_id, hg, IsIso.hom_inv_id])
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact map_eq_of_classOf_eq M (by rw [classOf_comp, classOf_id, hg, IsIso.inv_hom_id])

end Reflection

end

end EnrichedModel

namespace EnrichedModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] enrichedCategory

/-! ### Limits indexed by `ULift WalkingPair` -/

section PairLimits

variable {V : Type u} [Category.{w} V] [HasLimitsOfShape (Discrete (ULift.{w} WalkingPair)) V]
  [HasBinaryProducts V]

/-- A limit indexed by `ULift WalkingPair` is the binary product of the two values. -/
def limitPairIso (K : Discrete (ULift.{w} WalkingPair) ⥤ V) :
    limit K ≅ K.obj ⟨⟨.left⟩⟩ ⨯ K.obj ⟨⟨.right⟩⟩ where
  hom := prod.lift (limit.π K _) (limit.π K _)
  inv := limit.lift K ⟨_, Discrete.natTrans (fun j ↦ match j with
    | ⟨⟨.left⟩⟩ => prod.fst
    | ⟨⟨.right⟩⟩ => prod.snd)⟩
  hom_inv_id := by
    apply limit.hom_ext
    rintro ⟨⟨_ | _⟩⟩ <;> simp
  inv_hom_id := by
    apply prod.hom_ext <;> simp

theorem limit_lift_comp_limitPairIso_hom (K : Discrete (ULift.{w} WalkingPair) ⥤ V)
    (s : Cone K) :
    limit.lift K s ≫ (limitPairIso K).hom =
      prod.lift (s.π.app ⟨⟨.left⟩⟩) (s.π.app ⟨⟨.right⟩⟩) := by
  apply prod.hom_ext <;> simp [limitPairIso]

variable [ModelCategory V]

theorem fibration_limit_lift_pair {K : Discrete (ULift.{w} WalkingPair) ⥤ V} (s : Cone K)
    (h : Fibration (prod.lift (s.π.app ⟨⟨.left⟩⟩) (s.π.app ⟨⟨.right⟩⟩))) :
    Fibration (limit.lift K s) := by
  have e : limit.lift K s =
      prod.lift (s.π.app ⟨⟨.left⟩⟩) (s.π.app ⟨⟨.right⟩⟩) ≫ (limitPairIso K).inv := by
    rw [← limit_lift_comp_limitPairIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  infer_instance

theorem isFibrant_limit_pair (K : Discrete (ULift.{w} WalkingPair) ⥤ V)
    [IsFibrant (K.obj ⟨⟨.left⟩⟩)] [IsFibrant (K.obj ⟨⟨.right⟩⟩)] : IsFibrant (limit K) := by
  have := isFibrant_prod (K.obj ⟨⟨.left⟩⟩) (K.obj ⟨⟨.right⟩⟩)
  exact isFibrant_of_fibration (limitPairIso K).hom

end PairLimits


/-! ### The bifibrant part is locally fibrant -/

section LocallyFibrant

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [ModelCategory S]
  [IsMonoidalModelCategory S]

/-- The bifibrant part of a full subcategory of an `S`-enriched model category is locally
fibrant. -/
theorem isLocallyFibrant_smallModel {A : Type a} [Category.{w} A]
    [EnrichedOrdinaryCategory S A] [ModelCategory A] (hAe : IsEnrichedModelCategory S A)
    (U : ObjectProperty A) [Small.{w} U.FullSubcategory] :
    IsLocallyFibrant S (smallModel S (bifibrantPart U).FullSubcategory) := by
  intro x y
  have : IsCofibrant (originalObject S _ x).obj := (originalObject S _ x).property.2.1
  have : IsFibrant (originalObject S _ y).obj := (originalObject S _ y).property.2.2
  exact (hAe.modelTensors hAe.tensored.some).hom_isFibrant

end LocallyFibrant

/-! ### `π : P(U) → U°` is fully faithful -/

section FullyFaithful

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [ModelCategory S] [HasPullbacks S]
  [HasBinaryProducts S] {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A]
  [ModelCategory A] {U : ObjectProperty A} (M : EnrichedModelTensors S A)

include M

omit [HasPullbacks S] in
/-- `Map(X, X') → Map(X, B') × Map(X, C')` is a fibration: it is `Map(X, -)` applied to the
fibration `X' → B' × C'`, up to the comparison isomorphism of products. -/
theorem fibration_post (X Y : ChunkPaths S U) : Fibration (ChunkSpan.post S X.val Y.val) := by
  have : IsCofibrant X.val.apex := X.property.1.2.1
  have : Fibration (prod.lift Y.val.l Y.val.r) := Y.property.2.2.2.2.2
  let G := enrichedHomFunctor S A X.val.apex
  have := (M.tensorHom X.val.apex).rightAdjoint_preservesLimits
  have : Fibration (G.map (prod.lift Y.val.l Y.val.r)) :=
    M.fibration_eHomWhiskerLeft X.val.apex _
  have e : ChunkSpan.post S X.val Y.val =
      G.map (prod.lift Y.val.l Y.val.r) ≫ prodComparison G Y.val.left Y.val.right := by
    apply prod.hom_ext
    · rw [Category.assoc, prodComparison_fst, ← G.map_comp, prod.lift_fst]
      simp [ChunkSpan.post, G]
    · rw [Category.assoc, prodComparison_snd, ← G.map_comp, prod.lift_snd]
      simp [ChunkSpan.post, G]
  rw [e]
  infer_instance

omit [HasPullbacks S] in
/-- `Map(B, B') × Map(C, C') → Map(X, B') × Map(X, C')` is a weak equivalence between fibrant
objects. -/
theorem weakEquivalence_pre (X Y : ChunkPaths S U) :
    WeakEquivalence (ChunkSpan.pre S X.val Y.val) := by
  obtain ⟨hXa, hXl, hXr, hl, hr, -⟩ := X.property
  obtain ⟨-, hYl, hYr, -⟩ := Y.property
  have := hXa.2.1
  have := hXl.2.1
  have := hXr.2.1
  have := hYl.2.2
  have := hYr.2.2
  have := M.hom_isFibrant (X := X.val.left) (Y := Y.val.left)
  have := M.hom_isFibrant (X := X.val.right) (Y := Y.val.right)
  have := M.hom_isFibrant (X := X.val.apex) (Y := Y.val.left)
  have := M.hom_isFibrant (X := X.val.apex) (Y := Y.val.right)
  have := M.weakEquivalence_eHomWhiskerRight X.val.l Y.val.left
  have := M.weakEquivalence_eHomWhiskerRight X.val.r Y.val.right
  exact weakEquivalence_prodMap _ _

/-- The apex component `Map_P(φ, φ') → Map(X, X')` is a weak equivalence: it is a base change
of the weak equivalence `pre` along the fibration `post`. -/
theorem weakEquivalence_apexMap (X Y : ChunkPaths S U) :
    WeakEquivalence (ChunkSpan.apexMap S X.val Y.val) := by
  obtain ⟨hXa, hXl, hXr, -⟩ := X.property
  obtain ⟨-, hYl, hYr, -⟩ := Y.property
  have := hXa.2.1
  have := hXl.2.1
  have := hXr.2.1
  have := hYl.2.2
  have := hYr.2.2
  have := M.hom_isFibrant (X := X.val.left) (Y := Y.val.left)
  have := M.hom_isFibrant (X := X.val.right) (Y := Y.val.right)
  have := M.hom_isFibrant (X := X.val.apex) (Y := Y.val.left)
  have := M.hom_isFibrant (X := X.val.apex) (Y := Y.val.right)
  have := isFibrant_prod (X.val.apex ⟶[S] Y.val.left) (X.val.apex ⟶[S] Y.val.right)
  have := isFibrant_prod (X.val.left ⟶[S] Y.val.left) (X.val.right ⟶[S] Y.val.right)
  have := fibration_post M X Y
  have := weakEquivalence_pre M X Y
  exact weakEquivalence_of_isPullback_of_fibrant (IsPullback.of_hasPullback _ _)

/-- **HTT Theorem A.3.4.8, first step.** The functor `π : P(U) → U°` is fully faithful: its
maps of mapping objects are weak equivalences. -/
theorem weakEquivalence_pathLeft_map (X Y : ChunkPaths S U) :
    WeakEquivalence ((pathLeft S U).map X Y) := by
  obtain ⟨hXa, hXl, -, hl, -⟩ := X.property
  obtain ⟨hYa, hYl, -, hYl', -⟩ := Y.property
  have := hXa.2.1
  have := hXl.2.1
  have := hYa.2.2
  have := hYl.2.2
  have := weakEquivalence_apexMap M X Y
  have := M.weakEquivalence_eHomWhiskerLeft X.val.apex Y.val.l
  have := M.weakEquivalence_eHomWhiskerRight X.val.l Y.val.left
  have : WeakEquivalence (ChunkSpan.leftMap S X.val Y.val ≫
      eHomWhiskerRight S X.val.l Y.val.left) := by
    rw [← ChunkSpan.comm_left]
    infer_instance
  change WeakEquivalence (ChunkSpan.leftMap S X.val Y.val)
  exact weakEquivalence_of_postcomp (ChunkSpan.leftMap S X.val Y.val)
    (eHomWhiskerRight S X.val.l Y.val.left)

end FullyFaithful

/-! ### Binary products of enriched categories as strict limits -/

section Products

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

/-- The two-object diagram of enriched categories, indexed in the universe of the base. -/
abbrev pairDiagram (B₁ B₂ : EnrichedCat.{w, u, w} V) :
    Discrete (ULift.{w} WalkingPair) ⥤ EnrichedCat.{w, u, w} V :=
  (Discrete.equivalence Equiv.ulift).functor ⋙ pair B₁ B₂

variable {C B₁ B₂ : EnrichedCat.{w, u, w} V} (F : C ⟶ B₁) (G : C ⟶ B₂)

/-- The cone of two enriched functors with a common source. -/
abbrev pairCone : Cone (pairDiagram B₁ B₂) :=
  (BinaryFan.mk F G).whisker (Discrete.equivalence Equiv.ulift).functor

variable [HasLimitsOfShape (Discrete (ULift.{w} WalkingPair)) V]

/-- The enriched functor `(F, G)` to the strict limit, with objects pairs and mapping
objects the products of the mapping objects. -/
abbrev pairLift : C ⟶ limitEnriched (pairDiagram B₁ B₂) :=
  limitEnrichedLift _ (pairCone F G)

variable (B₁ B₂) in
/-- The strict limit with its two projections is a binary product. -/
def pairLimitIsLimit :
    IsLimit (BinaryFan.mk (X := B₁) (Y := B₂)
      (limitEnrichedProjection (pairDiagram B₁ B₂) ⟨⟨.left⟩⟩)
      (limitEnrichedProjection (pairDiagram B₁ B₂) ⟨⟨.right⟩⟩)) :=
  IsLimit.ofWhiskerEquivalence (Discrete.equivalence Equiv.ulift)
    ((limitEnrichedIsLimit _).ofIsoLimit (Cone.ext (Iso.refl _) (by
      rintro ⟨⟨_ | _⟩⟩ <;> exact (Category.id_comp _).symm)))

theorem prod_lift_eq_pairLift [HasBinaryProduct B₁ B₂] :
    prod.lift F G = pairLift F G ≫
      ((pairLimitIsLimit B₁ B₂).conePointUniqueUpToIso (limit.isLimit (pair B₁ B₂))).hom := by
  have h₁ := IsLimit.conePointUniqueUpToIso_hom_comp (pairLimitIsLimit B₁ B₂)
    (limit.isLimit (pair B₁ B₂)) ⟨WalkingPair.left⟩
  have h₂ := IsLimit.conePointUniqueUpToIso_hom_comp (pairLimitIsLimit B₁ B₂)
    (limit.isLimit (pair B₁ B₂)) ⟨WalkingPair.right⟩
  apply prod.hom_ext
  · rw [prod.lift_fst, Category.assoc]
    erw [h₁]
    exact ((limitEnrichedIsLimit _).fac (pairCone F G) ⟨⟨.left⟩⟩).symm
  · rw [prod.lift_snd, Category.assoc]
    erw [h₂]
    exact ((limitEnrichedIsLimit _).fac (pairCone F G) ⟨⟨.right⟩⟩).symm

theorem fibration_prod_lift_of_pairLift [ModelCategory (EnrichedCat.{w, u, w} V)]
    (h : Fibration (pairLift F G)) : Fibration (prod.lift F G) := by
  rw [prod_lift_eq_pairLift]
  infer_instance

section Model

variable [ModelCategory V]

variable (B₁ B₂) in
theorem isLocallyFibrant_pairLimit (h₁ : IsLocallyFibrant V B₁) (h₂ : IsLocallyFibrant V B₂) :
    IsLocallyFibrant V (limitEnriched (pairDiagram B₁ B₂)) := fun x y ↦ by
  have : IsFibrant ((limitHomDiagram _ x y).obj ⟨⟨.left⟩⟩) := h₁ _ _
  have : IsFibrant ((limitHomDiagram _ x y).obj ⟨⟨.right⟩⟩) := h₂ _ _
  exact isFibrant_limit_pair _

/-- The maps of mapping objects of `(F, G)` are the maps `(F, G)` into the products. -/
theorem hasHomFibrations_pairLift
    (h : ∀ x y, Fibration (prod.lift (F.map x y) (G.map x y))) :
    HasHomFibrations (pairLift F G) :=
  fun x y ↦ fibration_limit_lift_pair (originalHomCone (pairCone F G) x y) (h x y)

end Model

section Lifts

variable {H : Type u₁} [Category.{v₁} H] [MonoidalCategory H] (L : V ⥤ H) [L.LaxMonoidal]

/-- Two enriched functors with a common source lift pairs of equivalences jointly: for an
object `x` and equivalences `F(x) → y₁` and `G(x) → y₂` there is an equivalence `x → y'`
with `F(y') = y₁` and `G(y') = y₂` lifting both. -/
def HasJointEquivalenceLifts {B : Type a} {D₁ : Type b} {D₂ : Type d}
    [EnrichedCategory V B] [EnrichedCategory V D₁] [EnrichedCategory V D₂]
    (F : EnrichedFunctor V B D₁) (G : EnrichedFunctor V B D₂) : Prop :=
  ∀ (x : B) (y₁ : D₁) (y₂ : D₂) (f₁ : 𝟙_ V ⟶ (F.obj x ⟶[V] y₁)) (f₂ : 𝟙_ V ⟶ (G.obj x ⟶[V] y₂)),
    IsEnrichedEquivalence L f₁ → IsEnrichedEquivalence L f₂ →
    ∃ (y' : B) (h₁ : F.obj y' = y₁) (h₂ : G.obj y' = y₂) (g : 𝟙_ V ⟶ (x ⟶[V] y')),
      IsEnrichedEquivalence L g ∧ g ≫ mapHomToEndpoint F h₁ = f₁ ∧
        g ≫ mapHomToEndpoint G h₂ = f₂

theorem pairLift_mapHomToEndpoint {x y' : C} {y : limitEnriched (pairDiagram B₁ B₂)}
    (h : (pairLift F G).obj y' = y) (g : 𝟙_ V ⟶ (x ⟶[V] y'))
    (f : 𝟙_ V ⟶ ((pairLift F G).obj x ⟶[V] y))
    (h₁ : F.obj y' = y.val ⟨⟨.left⟩⟩) (h₂ : G.obj y' = y.val ⟨⟨.right⟩⟩)
    (e₁ : g ≫ mapHomToEndpoint F h₁ = f ≫ limit.π _ ⟨⟨.left⟩⟩)
    (e₂ : g ≫ mapHomToEndpoint G h₂ = f ≫ limit.π _ ⟨⟨.right⟩⟩) :
    g ≫ mapHomToEndpoint (pairLift F G) h = f := by
  subst h
  rw [mapHomToEndpoint_rfl]
  apply limit.hom_ext
  rintro ⟨⟨_ | _⟩⟩
  · rw [show mapHomToEndpoint F h₁ = F.map x y' from mapHomToEndpoint_rfl F x y'] at e₁
    rw [Category.assoc, ← e₁]
    exact congrArg (g ≫ ·) (limit.lift_π _ _)
  · rw [show mapHomToEndpoint G h₂ = G.map x y' from mapHomToEndpoint_rfl G x y'] at e₂
    rw [Category.assoc, ← e₂]
    exact congrArg (g ≫ ·) (limit.lift_π _ _)

/-- Joint lifts of pairs of equivalences give condition (ii') of HTT Remark A.3.2.10 for the
functor `(F, G)` to the product. -/
theorem hasEquivalenceLifts_pairLift
    (h : HasJointEquivalenceLifts L (show EnrichedFunctor V C B₁ from F)
      (show EnrichedFunctor V C B₂ from G)) :
    HasEquivalenceLifts L (pairLift F G) := by
  intro x y f hf
  obtain ⟨y', h₁, h₂, g, hg, e₁, e₂⟩ := h x (y.val ⟨⟨.left⟩⟩) (y.val ⟨⟨.right⟩⟩)
    (f ≫ (limitEnrichedProjection (pairDiagram B₁ B₂) ⟨⟨.left⟩⟩).map _ _)
    (f ≫ (limitEnrichedProjection (pairDiagram B₁ B₂) ⟨⟨.right⟩⟩).map _ _)
    (hf.map (limitEnrichedProjection _ ⟨⟨.left⟩⟩))
    (hf.map (limitEnrichedProjection _ ⟨⟨.right⟩⟩))
  have hy : (pairLift F G).obj y' = y := by
    apply LimitObjects.ext
    funext j
    rcases j with ⟨⟨_ | _⟩⟩
    exacts [h₁, h₂]
  exact ⟨y', hy, g, hg, pairLift_mapHomToEndpoint F G hy g f h₁ h₂ e₁ e₂⟩

end Lifts

end Products


/-! ### Lifting pairs of equivalences along `π × π'` -/

section JointLifts

open EnrichedChunk
open scoped EnrichedChunk

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [ModelCategory S]
  [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal] [IsCofibrant (𝟙_ S)]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
  {U : ObjectProperty A}

/-- The two endpoints `B', C'` of a family over `FanShape 2`. -/
abbrev endpointPair (y₁ y₂ : (bifibrantPart U).FullSubcategory) : Fin 2 → A :=
  Fin.cases (motive := fun _ ↦ A) y₁.obj (fun _ ↦ y₂.obj)

/-- The legs `X → B'` and `X → C'` of a family over `FanShape 2`. -/
abbrev composedLegs (X : ChunkPaths S U) (y₁ y₂ : (bifibrantPart U).FullSubcategory)
    (u₁ : X.val.left ⟶ y₁.obj) (u₂ : X.val.right ⟶ y₂.obj) :
    ∀ i, X.val.apex ⟶ endpointPair y₁ y₂ i :=
  Fin.cases (motive := fun i ↦ X.val.apex ⟶ endpointPair y₁ y₂ i)
    (X.val.l ≫ u₁) (fun _ ↦ X.val.r ≫ u₂)

/-- The family `X → B', X → C'` obtained by composing the legs of `X → B × C` with maps
`B → B'` and `C → C'`. -/
def composedFamily (X : ChunkPaths S U) (y₁ y₂ : (bifibrantPart U).FullSubcategory)
    (u₁ : X.val.left ⟶ y₁.obj) (u₂ : X.val.right ⟶ y₂.obj) : Families U (FanShape 2) :=
  ⟨WithInitial.lift (Discrete.functor (endpointPair y₁ y₂))
    (fun j ↦ composedLegs X y₁ y₂ u₁ u₂ j.as) (by
      rintro ⟨i⟩ ⟨j⟩ ⟨⟨rfl⟩⟩
      simp), by
    rintro (⟨⟨i⟩⟩ | _)
    · fin_cases i
      · exact y₁.property.1
      · exact y₂.property.1
    · exact X.property.1.1⟩

/-- **HTT Theorem A.3.4.8, the lifting step.** Equivalences `B → B'` and `C → C'` from the
endpoints of `φ : X → B × C` lift jointly to an equivalence `φ → φ'` of `P(U)`, where
`X → X' → B' × C'` is the chosen factorization of `X → B' × C'`. -/
theorem hasJointEquivalenceLifts_path (M : EnrichedModelTensors S A)
    (K : FanFactorization S U 2) :
    HasJointEquivalenceLifts (homotopyBase S) (pathLeft S U) (pathRight S U) := by
  intro X y₁ y₂ f₁ f₂ hf₁ hf₂
  let u₁ : X.val.left ⟶ y₁.obj := (eHomEquiv S).symm f₁
  let u₂ : X.val.right ⟶ y₂.obj := (eHomEquiv S).symm f₂
  have e₁ : eHomEquiv S u₁ = f₁ := (eHomEquiv S).apply_symm_apply f₁
  have e₂ : eHomEquiv S u₂ = f₂ := (eHomEquiv S).apply_symm_apply f₂
  have hu₁ : WeakEquivalence u₁ := weakEquivalence_of_isEnrichedEquivalence M
    (X := X.leftObj) (Y := y₁) u₁ (by rw [e₁]; exact hf₁)
  have hu₂ : WeakEquivalence u₂ := weakEquivalence_of_isEnrichedEquivalence M
    (X := X.rightObj) (Y := y₂) u₂ (by rw [e₂]; exact hf₂)
  obtain ⟨hXa, hXl, hXr, hl, hr, -⟩ := X.property
  let D := composedFamily X y₁ y₂ u₁ u₂
  let Y : A := K.middle.obj D
  let j : X.val.apex ⟶ Y := K.left.component S D
  let r₁ : Y ⟶ y₁.obj := (K.right 0).component S D
  let r₂ : Y ⟶ y₂.obj := (K.right 1).component S D
  have hj₁ : j ≫ r₁ = X.val.l ≫ u₁ := by
    have h := K.factors D 0
    change j ≫ r₁ = composedLegs X y₁ y₂ u₁ u₂ 0 at h
    exact h
  have hj₂ : j ≫ r₂ = X.val.r ≫ u₂ := by
    have h := K.factors D 1
    change j ≫ r₂ = composedLegs X y₁ y₂ u₁ u₂ 1 at h
    exact h
  have hj : trivialCofibrations A j := K.trivialCofibration D
  have : Cofibration j := (cofibration_iff _).2 hj.1
  have : WeakEquivalence j := (weakEquivalence_iff _).2 hj.2
  have := hXa.2.1
  have : IsCofibrant Y := isCofibrant_of_cofibration j
  have : Fibration (prod.lift r₁ r₂) :=
    fibration_prod_lift_of_pi (endpointPair y₁ y₂) (fun i ↦ (K.right i).component S D)
      (K.fibration D)
  have := y₁.property.2.2
  have := y₂.property.2.2
  have := isFibrant_prod y₁.obj y₂.obj
  have : IsFibrant Y := isFibrant_of_fibration (prod.lift r₁ r₂)
  have : WeakEquivalence (j ≫ r₁) := by rw [hj₁]; infer_instance
  have : WeakEquivalence (j ≫ r₂) := by rw [hj₂]; infer_instance
  have : WeakEquivalence r₁ := weakEquivalence_of_precomp j r₁
  have : WeakEquivalence r₂ := weakEquivalence_of_precomp j r₂
  let Y' : ChunkPaths S U := ⟨⟨Y, y₁.obj, y₂.obj, r₁, r₂⟩,
    ⟨⟨K.middle_mem D, inferInstance, inferInstance⟩, y₁.property, y₂.property,
      inferInstance, inferInstance, inferInstance⟩⟩
  have hc₁ : eHomEquiv S j ≫ eHomWhiskerLeft S X.val.apex r₁ =
      f₁ ≫ eHomWhiskerRight S X.val.l y₁.obj := by
    rw [← eHomEquiv_comp_eHomWhiskerLeft, hj₁, eHomEquiv_comp_eHomWhiskerRight, e₁]
  have hc₂ : eHomEquiv S j ≫ eHomWhiskerLeft S X.val.apex r₂ =
      f₂ ≫ eHomWhiskerRight S X.val.r y₂.obj := by
    rw [← eHomEquiv_comp_eHomWhiskerLeft, hj₂, eHomEquiv_comp_eHomWhiskerRight, e₂]
  let g : 𝟙_ S ⟶ (X ⟶[S] Y') := ChunkSpan.homLift (eHomEquiv S j) f₁ f₂ hc₁ hc₂
  have hg₁ : g ≫ (pathLeft S U).map X Y' = f₁ := ChunkSpan.homLift_left _ _ _ hc₁ hc₂
  have hg₂ : g ≫ (pathRight S U).map X Y' = f₂ := ChunkSpan.homLift_right _ _ _ hc₁ hc₂
  refine ⟨Y', rfl, rfl, g, ?_, ?_, ?_⟩
  · refine (isEnrichedEquivalence_map_iff (L := homotopyBase S) (pathLeft S U)
      (weakEquivalence_pathLeft_map M) g).1 ?_
    rw [hg₁]
    exact hf₁
  · rw [mapHomToEndpoint_rfl]
    exact hg₁
  · rw [mapHomToEndpoint_rfl]
    exact hg₂

end JointLifts

/-! ### Joint lifts on small models -/

section SmallLifts

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {H : Type u₁} [Category.{v₁} H] [MonoidalCategory H] (L : V ⥤ H) [L.LaxMonoidal]

theorem isEnrichedEquivalence_comp_eqToHom_target {E : Type a} [EnrichedCategory V E]
    {x y y' : E} (e : y = y') (f : 𝟙_ V ⟶ (x ⟶[V] y)) :
    IsEnrichedEquivalence L (f ≫ eqToHom (congrArg (fun t ↦ x ⟶[V] t) e)) ↔
      IsEnrichedEquivalence L f := by
  subst e
  simp

theorem isEnrichedEquivalence_comp_eqToHom_source {E : Type a} [EnrichedCategory V E]
    {x x' y : E} (e : x = x') (f : 𝟙_ V ⟶ (x ⟶[V] y)) :
    IsEnrichedEquivalence L (f ≫ eqToHom (congrArg (fun t ↦ t ⟶[V] y) e)) ↔
      IsEnrichedEquivalence L f := by
  subst e
  simp

omit [MonoidalCategory H] in
theorem eqToHom_comp_map_right {B : Type a} {D : Type b} [EnrichedCategory V B]
    [EnrichedCategory V D] (F : EnrichedFunctor V B D) (x : B) {z z' : B} (e : z = z') :
    eqToHom (congrArg (fun t ↦ x ⟶[V] t) e) ≫ F.map x z' =
      F.map x z ≫ eqToHom (congrArg (fun t ↦ F.obj x ⟶[V] F.obj t) e) := by
  subst e
  simp

variable [ModelCategory V] [L.IsLocalization (weakEquivalences V)]

/-- An arrow of the small model is an equivalence exactly when it is one of the original
enriched category. -/
theorem isEnrichedEquivalence_smallModel_iff {B : Type a} [EnrichedCategory V B] [Small.{w} B]
    {x y : smallModel V B} (f : 𝟙_ V ⟶ (x ⟶[V] y)) :
    IsEnrichedEquivalence L (C := B) (x := originalObject V B x) (y := originalObject V B y) f ↔
      IsEnrichedEquivalence L f := by
  have h := isEnrichedEquivalence_map_iff (L := L) (toOriginal V B)
    (fun _ _ ↦ (weakEquivalence_iff _).2 (MorphismProperty.id_mem _ _)) f
  rw [show (toOriginal V B).map x y = 𝟙 _ from rfl, Category.comp_id] at h
  exact h

/-- Joint lifts of equivalences pass to the small models. -/
theorem HasJointEquivalenceLifts.smallMap {B : Type a} {D₁ : Type b} {D₂ : Type d}
    [EnrichedCategory V B] [EnrichedCategory V D₁] [EnrichedCategory V D₂] [Small.{w} B]
    [Small.{w} D₁] [Small.{w} D₂] {F : EnrichedFunctor V B D₁} {G : EnrichedFunctor V B D₂}
    (h : HasJointEquivalenceLifts L F G) :
    HasJointEquivalenceLifts L
      (show EnrichedFunctor V (smallModel V B) (smallModel V D₁) from EnrichedModel.smallMap F)
      (show EnrichedFunctor V (smallModel V B) (smallModel V D₂) from
        EnrichedModel.smallMap G) := by
  intro x y₁ y₂ f₁ f₂ hf₁ hf₂
  let X := originalObject V B x
  have ex₁ : originalObject V D₁ ((EnrichedModel.smallMap F).obj x) = F.obj X :=
    (equivShrink D₁).symm_apply_apply _
  have ex₂ : originalObject V D₂ ((EnrichedModel.smallMap G).obj x) = G.obj X :=
    (equivShrink D₂).symm_apply_apply _
  obtain ⟨Y, h₁, h₂, g, hg, e₁, e₂⟩ := h X (originalObject V D₁ y₁) (originalObject V D₂ y₂)
    (f₁ ≫ eqToHom (congrArg (fun t ↦ t ⟶[V] originalObject V D₁ y₁) ex₁))
    (f₂ ≫ eqToHom (congrArg (fun t ↦ t ⟶[V] originalObject V D₂ y₂) ex₂))
    ((isEnrichedEquivalence_comp_eqToHom_source L ex₁ _).2
      ((isEnrichedEquivalence_smallModel_iff L f₁).2 hf₁))
    ((isEnrichedEquivalence_comp_eqToHom_source L ex₂ _).2
      ((isEnrichedEquivalence_smallModel_iff L f₂).2 hf₂))
  have eY : Y = originalObject V B (equivShrink B Y) := ((equivShrink B).symm_apply_apply Y).symm
  have hs₁ : (EnrichedModel.smallMap F).obj (equivShrink B Y) = y₁ := by
    change equivShrink D₁ (F.obj (originalObject V B (equivShrink B Y))) = y₁
    rw [← eY, h₁, Equiv.apply_symm_apply]
  have hs₂ : (EnrichedModel.smallMap G).obj (equivShrink B Y) = y₂ := by
    change equivShrink D₂ (G.obj (originalObject V B (equivShrink B Y))) = y₂
    rw [← eY, h₂, Equiv.apply_symm_apply]
  refine ⟨equivShrink B Y, hs₁, hs₂, g ≫ eqToHom (congrArg (fun t ↦ X ⟶[V] t) eY),
    (isEnrichedEquivalence_smallModel_iff L _).1
      ((isEnrichedEquivalence_comp_eqToHom_target L eY g).2 hg), ?_, ?_⟩
  · have e := congrArg
      (· ≫ eqToHom (congrArg (fun t ↦ t ⟶[V] originalObject V D₁ y₁) ex₁).symm) e₁
    simp only [mapHomToEndpoint, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id] at e
    change (g ≫ eqToHom _) ≫ (F.map X _ ≫ eqToHom _) ≫ eqToHom _ = f₁
    simp only [Category.assoc]
    rw [reassoc_of% (eqToHom_comp_map_right F X eY)]
    simp only [eqToHom_trans]
    exact e
  · have e := congrArg
      (· ≫ eqToHom (congrArg (fun t ↦ t ⟶[V] originalObject V D₂ y₂) ex₂).symm) e₂
    simp only [mapHomToEndpoint, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id] at e
    change (g ≫ eqToHom _) ≫ (G.map X _ ≫ eqToHom _) ≫ eqToHom _ = f₂
    simp only [Category.assoc]
    rw [reassoc_of% (eqToHom_comp_map_right G X eY)]
    simp only [eqToHom_trans]
    exact e

end SmallLifts

/-! ### HTT Theorem A.3.4.8 -/

section Theorem

open EnrichedChunk
open scoped EnrichedChunk

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]

/-- `π : P(U) → U°` is a weak equivalence of `S`-enriched categories: it is fully faithful,
and surjective on objects since `τ` is a section. -/
theorem weakEquivalence_smallMap_pathLeft (hS : IsExcellentModelCategory S)
    (hAe : IsEnrichedModelCategory S A) (U : ObjectProperty A) [Small.{w} U.FullSubcategory]
    (K : FanFactorization S U 2) :
    letI := hS.enrichedModel
    WeakEquivalence (smallMap (pathLeft S U)) := by
  let := hS.enrichedModel
  let M := hAe.modelTensors hAe.tensored.some
  have h : smallMap (pathSection S U K) ≫ smallMap (pathLeft S U) = 𝟙 _ := by
    rw [smallMap_comp, pathSection_comp_pathLeft, smallMap_id]
  rw [weakEquivalence_iff, hS.enrichedModel_weakEquivalences]
  refine enrichedWeakEquivalences_of_surjective S _
    (fun y ↦ ⟨(smallMap (pathSection S U K)).obj y,
      congrArg (fun F : smallModel S (bifibrantPart U).FullSubcategory ⟶
        smallModel S (bifibrantPart U).FullSubcategory ↦ F.obj y) h⟩)
    (fun x y ↦ ?_)
  have := weakEquivalence_pathLeft_map M (originalObject S _ x) (originalObject S _ y)
  change WeakEquivalence ((pathLeft S U).map _ _ ≫ eqToHom _)
  infer_instance

/-- **HTT Theorem A.3.4.8**, the section: `τ : U° → P(U)` is a weak equivalence of
`S`-enriched categories. -/
theorem weakEquivalence_smallMap_pathSection (hS : IsExcellentModelCategory S)
    (hAe : IsEnrichedModelCategory S A) (U : ObjectProperty A) [Small.{w} U.FullSubcategory]
    (K : FanFactorization S U 2) :
    letI := hS.enrichedModel
    WeakEquivalence (smallMap (pathSection S U K)) := by
  let := hS.enrichedModel
  have := weakEquivalence_smallMap_pathLeft hS hAe U K
  have h : smallMap (pathSection S U K) ≫ smallMap (pathLeft S U) = 𝟙 _ := by
    rw [smallMap_comp, pathSection_comp_pathLeft, smallMap_id]
  exact weakEquivalence_of_postcomp_of_fac h

/-- **HTT Theorem A.3.4.8**, the fibration: `π × π' : P(U) → U° × U°` is a fibration of
`Cat_S`. -/
theorem fibration_prod_lift_smallMap_path (hS : IsExcellentModelCategory S)
    (hAe : IsEnrichedModelCategory S A) (U : ObjectProperty A) [Small.{w} U.FullSubcategory]
    (K : FanFactorization S U 2) :
    letI := hS.enrichedModel
    Fibration (prod.lift (smallMap (pathLeft S U)) (smallMap (pathRight S U))) := by
  let := hS.enrichedModel
  have := hS.allCofibrant (𝟙_ S)
  let M := hAe.modelTensors hAe.tensored.some
  let B := smallModel S (bifibrantPart U).FullSubcategory
  have hB : IsLocallyFibrant S B := isLocallyFibrant_smallModel hAe U
  have hD := isLocallyFibrant_pairLimit B B hB hB
  have := hS.isFibrant_of_isLocallyFibrant _ hD
  apply fibration_prod_lift_of_pairLift
  refine (hS.fibration_iff_isLocalFibration _ inferInstance).2 ?_
  refine (isLocalFibration_iff_hasEquivalenceLifts (homotopyBase S) _ hD).2 ⟨?_, ?_⟩
  · refine hasHomFibrations_pairLift _ _ (fun x y ↦ ?_)
    let X := originalObject S (ChunkPaths S U) x
    let Y := originalObject S (ChunkPaths S U) y
    have := fibration_post M X Y
    have : Fibration (pullback.snd (ChunkSpan.post S X.val Y.val)
        (ChunkSpan.pre S X.val Y.val)) := by
      rw [fibration_iff]
      exact MorphismProperty.pullback_snd _ _ ((fibration_iff _).1 this)
    have e : prod.lift (ChunkSpan.leftMap S X.val Y.val) (ChunkSpan.rightMap S X.val Y.val) =
        pullback.snd _ _ := by
      apply prod.hom_ext <;> simp
    change Fibration (prod.lift ((pathLeft S U).map X Y ≫ eqToHom _)
      ((pathRight S U).map X Y ≫ eqToHom _))
    rw [← prod.lift_map]
    change Fibration (prod.lift (ChunkSpan.leftMap S X.val Y.val)
      (ChunkSpan.rightMap S X.val Y.val) ≫ _)
    rw [e]
    infer_instance
  · exact hasEquivalenceLifts_pairLift _ _ _ ((hasJointEquivalenceLifts_path M K).smallMap _)

/-- **HTT Theorem A.3.4.8.** Let `S` be an excellent model category, `A` an `S`-enriched model
category and `U` a full subcategory with a small set of objects carrying an enriched
functorial factorization `K` of A.3.4.1(a) for pairs (for instance, a chunk). Then `τ` is a
weak equivalence and `π × π'` is a fibration of `Cat_S`: `P(U)` is a path object for `U°`. -/
theorem pathObject_of_fanFactorization (hS : IsExcellentModelCategory S)
    (hAe : IsEnrichedModelCategory S A) (U : ObjectProperty A) [Small.{w} U.FullSubcategory]
    (K : FanFactorization S U 2) :
    letI := hS.enrichedModel
    WeakEquivalence (smallMap (pathSection S U K)) ∧
      Fibration (prod.lift (smallMap (pathLeft S U)) (smallMap (pathRight S U))) :=
  ⟨weakEquivalence_smallMap_pathSection hS hAe U K, fibration_prod_lift_smallMap_path hS hAe U K⟩

end Theorem

end

end EnrichedModel

end HigherToposTheory
