module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.MappingSpaceReflection
public import HigherToposTheory.Chapter1.ProjectiveDiagramFiberedRestriction

/-!
# Lower-ideal lift families for HTT Proposition A.3.6.15

[HTT Proposition A.3.6.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=920),
printed pp. 902–903. The printed proof compares `Map(C, Z(a))` with
`Map(W(a), X)` through a pullback indexed by the pairs `b ≤ a`. As printed, that
pullback needs a map `Y(a) → Y(b)` in the wrong direction. Following the repair in
[Hub #3407](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3407#issuecomment-8027784769),
we replace it by the simplicial set `H(a)` of strict natural lift families on the
whole lower ideal `{b ≤ a}`. Its simplices are a map `C ⊗ Δ[n] → Z(a)` together
with a family `W(b) ⊗ Δ[n] → P(a, b)`, natural in `b ≤ a`, lying over the original
product projections.

The projection `H(a) → Map(C, Z(a))` is a trivial Kan fibration. This uses the
projective cofibrancy of `W` on the lower ideal and the pushout-product axiom.
The evaluation of the family at `a` followed by the original evaluation
`P(a, a) → X` gives a natural map `H(a) → Map(W(a), X)`.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite SSet
open EnrichedOrdinaryCategory MonoidalCategory OrderDual
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Projective cofibrancy and lower ideals -/

section Projective

variable {J : Type u} [SmallCategory J] {N : Type v} [Category.{u} N] [ModelCategory N]

/-- A projectively cofibrant diagram lifts against objectwise trivial fibrations. -/
theorem projectivelyCofibrant_exists_lift [HasInitial (J ⥤ N)] {W : J ⥤ N}
    (hW : ProjectivelyCofibrant W) {P Q : J ⥤ N} (p : P ⟶ Q)
    (hp : ∀ j, trivialFibrations N (p.app j)) (f : W ⟶ Q) : ∃ l : W ⟶ P, l ≫ p = f := by
  have h : HasLiftingProperty (initial.to W) p := hW p
    ⟨fun j ↦ (hp j).1, fun j ↦ (hp j).2⟩
  let sq : CommSq (initial.to P) (initial.to W) p f := ⟨initial.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- The lower ideal of an element of a poset. -/
abbrev Low {A : Type u} [PartialOrder A] (a : A) := {b : A // b ≤ a}

/-- The inclusion of a lower ideal. -/
@[expose] def lowInclusion {A : Type u} [PartialOrder A] (a : A) : Low a ⥤ A :=
  (show Monotone (Subtype.val : Low a → A) from fun _ _ h ↦ h).functor

@[simp]
theorem lowInclusion_obj {A : Type u} [PartialOrder A] (a : A) (b : Low a) :
    (lowInclusion a).obj b = b.val := rfl

/-- A subposet closed downwards is fibered in sets over the ambient poset. -/
theorem isFiberedInSets_subtype {A : Type u} [PartialOrder A] (S : Set A)
    (hS : ∀ ⦃x y⦄, x ≤ y → y ∈ S → x ∈ S) :
    IsFiberedInSets ((show Monotone (Subtype.val : S → A) from fun _ _ h ↦ h).functor) := by
  intro y c f
  refine ⟨{ default := ⟨⟨⟨c, hS (leOfHom f) y.2⟩, rfl⟩, homOfLE (leOfHom f),
      Subsingleton.elim _ _⟩, uniq := ?_ }⟩
  rintro ⟨⟨⟨x, hx⟩, hxc⟩, hom, over⟩
  change x = c at hxc
  subst hxc
  congr 1

variable [HasColimitsOfSize.{u, u} N] [HasLimitsOfSize.{u, u} N]

/-- Restriction to a subposet closed downwards preserves projective cofibrancy. -/
theorem projectivelyCofibrant_restrict {A : Type u} [PartialOrder A] (S : Set A)
    (hS : ∀ ⦃x y⦄, x ≤ y → y ∈ S → x ∈ S) {W : A ⥤ N} (hW : ProjectivelyCofibrant W) :
    ProjectivelyCofibrant
      ((show Monotone (Subtype.val : S → A) from fun _ _ h ↦ h).functor ⋙ W) := by
  let g := (show Monotone (Subtype.val : S → A) from fun _ _ h ↦ h).functor
  have hr := (isFiberedInSets_subtype S hS).projectiveCofibrations_restriction (A := N)
    (initial.to W) hW
  intro P Q p hp
  refine ⟨fun {t f} sq ↦ ?_⟩
  have hi (x : S) : IsInitial ((g ⋙ ⊥_ (A ⥤ N)).obj x) :=
    IsInitial.isInitialObj ((evaluation A N).obj x.val) _ initialIsInitial
  let z : g ⋙ ⊥_ (A ⥤ N) ⟶ P :=
    { app := fun x ↦ (hi x).to _
      naturality := fun _ _ _ ↦ (hi _).hom_ext _ _ }
  have := hr p hp
  let sq' : CommSq z (Functor.whiskerLeft g (initial.to W)) p f :=
    ⟨by ext x; exact (hi x).hom_ext _ _⟩
  exact ⟨⟨{ l := sq'.lift, fac_left := initial.hom_ext _ _, fac_right := sq'.fac_right }⟩⟩

/-- Restriction to a lower ideal preserves projective cofibrancy. -/
theorem projectivelyCofibrant_restrictLow {A : Type u} [PartialOrder A] (a : A)
    {W : A ⥤ N} (hW : ProjectivelyCofibrant W) : ProjectivelyCofibrant (lowInclusion a ⋙ W) :=
  projectivelyCofibrant_restrict {b | b ≤ a} (fun _ _ h hy ↦ h.trans hy) hW

/-- Restriction to the elements below the greatest one preserves projective cofibrancy. -/
theorem projectivelyCofibrant_restrictBelowTop {A : Type u} [PartialOrder A] [OrderTop A]
    {W : A ⥤ N} (hW : ProjectivelyCofibrant W) :
    ProjectivelyCofibrant (belowTopInclusion ⋙ W) :=
  projectivelyCofibrant_restrict {b | b ≠ ⊤} (fun _ _ h hy hx ↦ hy (top_le_iff.1 (hx ▸ h))) hW

end Projective

/-! ### Lifting tensored diagrams -/

section TensorLift

variable {N : Type v} [Category.{u} N] [ModelCategory N] [EnrichedOrdinaryCategory SSet.{u} N]
  (T : SimplicialTensorCotensor (C := N)) (hT : T.IsModelCompatible)

include hT in
/-- The cotensor comparison of a monomorphism with a trivial fibration is a trivial
fibration (the pushout-product axiom). -/
theorem cotensorComparison_trivialFibration {K L : SSet.{u}} (j : K ⟶ L) [Mono j] {X Y : N}
    (p : X ⟶ Y) (hp : trivialFibrations N p) : trivialFibrations N (T.cotensorComparison j p) := by
  rw [← cofibrations_rlp]
  intro A B i hi
  apply (T.hasLiftingProperty_cotensorComparison i j p).1
  rw [← cofibrations_rlp] at hp
  exact hp _ ((cofibration_iff _).1 (hT.1 i j ((cofibration_iff _).2 hi) inferInstance))

variable {J : Type u} [SmallCategory J] [HasInitial (J ⥤ N)]

include hT in
/-- **Projective lifting of tensored families.** For a projectively cofibrant
diagram `W` and a monomorphism `j : K → L`, the pointwise tensor `W ⊗ j` lifts
against every objectwise trivial fibration. -/
theorem exists_tensorDiagram_lift {W : J ⥤ N} (hW : ProjectivelyCofibrant W)
    {K L : SSet.{u}} (j : K ⟶ L) [Mono j] {P Q : J ⥤ N} (p : P ⟶ Q)
    (hp : ∀ b, trivialFibrations N (p.app b))
    (u : W ⋙ T.tensor.flip.obj K ⟶ P) (v : W ⋙ T.tensor.flip.obj L ⟶ Q)
    (w : u ≫ p = Functor.whiskerLeft W (T.tensor.flip.map j) ≫ v) :
    ∃ l : W ⋙ T.tensor.flip.obj L ⟶ P,
      Functor.whiskerLeft W (T.tensor.flip.map j) ≫ l = u ∧ l ≫ p = v := by
  let B : J ⥤ N :=
    { obj := fun b ↦ pullback ((T.cotensor.obj (op K)).map (p.app b))
        ((T.cotensor.map j.op).app (Q.obj b))
      map := fun {b b'} f ↦ pullback.map _ _ _ _ ((T.cotensor.obj (op K)).map (P.map f))
        ((T.cotensor.obj (op L)).map (Q.map f)) ((T.cotensor.obj (op K)).map (Q.map f))
        (by rw [← Functor.map_comp, ← Functor.map_comp, p.naturality])
        ((T.cotensor.map j.op).naturality (Q.map f)).symm
      map_id := fun b ↦ by ext <;> simp
      map_comp := fun f g ↦ by ext <;> simp }
  let c : P ⋙ T.cotensor.obj (op L) ⟶ B :=
    { app := fun b ↦ pullback.lift ((T.cotensor.map j.op).app (P.obj b))
        ((T.cotensor.obj (op L)).map (p.app b)) ((T.cotensor.map j.op).naturality _).symm
      naturality := fun b b' f ↦ by
        ext
        · simp [B]
        · simp [B, ← Functor.map_comp, p.naturality] }
  have hc (b : J) : trivialFibrations N (c.app b) :=
    cotensorComparison_trivialFibration T hT j (p.app b) (hp b)
  have hw (b : J) : T.tensorCotensor.homEquiv (u.app b) ≫ (T.cotensor.obj (op K)).map (p.app b) = T.tensorCotensor.homEquiv (v.app b) ≫ (T.cotensor.map j.op).app (Q.obj b) := by
    have h := congrArg T.tensorCotensor.homEquiv (NatTrans.congr_app w b)
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app] at h
    rw [← T.tensorCotensor.homEquiv_naturality_three, h]
    exact T.tensorCotensor.homEquiv_naturality_one j (v.app b)
  let m : W ⟶ B :=
    { app := fun b ↦ pullback.lift (T.tensorCotensor.homEquiv (u.app b)) (T.tensorCotensor.homEquiv (v.app b)) (hw b)
      naturality := fun b b' f ↦ by
        ext
        · simp only [B, Category.assoc, limit.lift_π, PullbackCone.mk_π_app, pullback.lift_fst_assoc]
          rw [← T.tensorCotensor.homEquiv_naturality_three, ← u.naturality]
          exact (T.tensorCotensor.homEquiv_naturality_two (W.map f) (u.app b')).symm
        · simp only [B, Category.assoc, limit.lift_π, PullbackCone.mk_π_app, pullback.lift_snd_assoc]
          rw [← T.tensorCotensor.homEquiv_naturality_three, ← v.naturality]
          exact (T.tensorCotensor.homEquiv_naturality_two (W.map f) (v.app b')).symm }
  obtain ⟨l', hl'⟩ := projectivelyCofibrant_exists_lift hW c hc m
  have hl'b (b : J) : l'.app b ≫ c.app b = m.app b := NatTrans.congr_app hl' b
  refine ⟨{ app := fun b ↦ T.tensorCotensor.homEquiv.symm (l'.app b)
            naturality := fun b b' f ↦ by
              apply T.tensorCotensor.homEquiv.injective
              change T.tensorCotensor.homEquiv ((T.tensor.flip.obj L).map (W.map f) ≫ _) =
                T.tensorCotensor.homEquiv (_ ≫ P.map f)
              rw [T.tensorCotensor.homEquiv_naturality_two,
                T.tensorCotensor.homEquiv_naturality_three, Equiv.apply_symm_apply,
                Equiv.apply_symm_apply]
              exact l'.naturality f }, ?_, ?_⟩
  · ext b
    apply T.tensorCotensor.homEquiv.injective
    rw [NatTrans.comp_app, Functor.whiskerLeft_app]
    change T.tensorCotensor.homEquiv ((T.tensor.flip.map j).app (W.obj b) ≫
      T.tensorCotensor.homEquiv.symm (l'.app b)) = T.tensorCotensor.homEquiv (u.app b)
    rw [T.tensorCotensor.homEquiv_naturality_one, Equiv.apply_symm_apply]
    have h := congrArg (· ≫ pullback.fst _ _) (hl'b b)
    simpa [c, m] using h
  · ext b
    apply T.tensorCotensor.homEquiv.injective
    rw [NatTrans.comp_app]
    change T.tensorCotensor.homEquiv (T.tensorCotensor.homEquiv.symm (l'.app b) ≫ p.app b) =
      T.tensorCotensor.homEquiv (v.app b)
    rw [T.tensorCotensor.homEquiv_naturality_three, Equiv.apply_symm_apply]
    have h := congrArg (· ≫ pullback.snd _ _) (hl'b b)
    simpa [c, m] using h

end TensorLift

/-! ### Naturality of the product leg -/

section Leg

variable {N : Type v} [Category.{u} N] [ModelCategory N] [EnrichedOrdinaryCategory SSet.{u} N]
  (T : SimplicialTensorCotensor (C := N))

open StandardWeakExponentialSpan

/-- Postcomposition on mapping spaces. -/
abbrev mapR (X : N) {Y Y' : N} (f : Y ⟶ Y') :=
  ((eHomFunctor SSet.{u} N).obj (op X)).map f

/-- Precomposition on mapping spaces. -/
abbrev mapL {X X' : N} (f : X ⟶ X') (Y : N) :=
  ((eHomFunctor SSet.{u} N).map f.op).app Y

omit [ModelCategory N] in
theorem mapR_comp (X : N) {Y Y' Y'' : N} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    mapR X (f ≫ g) = mapR X f ≫ mapR X g :=
  Functor.map_comp _ _ _

omit [ModelCategory N] in
theorem mapR_id (X Y : N) : mapR X (𝟙 Y) = 𝟙 _ :=
  CategoryTheory.Functor.map_id _ _

omit [ModelCategory N] in
theorem mapL_mapR {X X' Y Y' : N} (f : X ⟶ X') (g : Y ⟶ Y') :
    mapL f Y ≫ mapR X g = mapR X' g ≫ mapL f Y' :=
  (((eHomFunctor SSet.{u} N).map f.op).naturality g).symm

omit [ModelCategory N] in
/-- The projection from a tensor is natural in the tensored object. -/
theorem tensorProjection_naturality_left {V V' : N} (k : V ⟶ V') (K : SSet.{u}) :
    (T.tensor.map k).app K ≫ tensorProjection T V' K = tensorProjection T V K ≫ k := by
  unfold tensorProjection
  rw [← Category.assoc, ← (T.tensor.map k).naturality, Category.assoc, Category.assoc]
  congr 1
  rw [← cancel_epi (T.tensorPointIso V).inv, ← Category.assoc,
    T.tensorPointIso_inv_naturality k, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]

/-- The transpose of the product leg. -/
theorem mappingProductLeg_transpose {Y Z W V : N} (q : V ⟶ W ⨯ Y) :
    T.tensorHom.homEquiv.symm (mappingProductLeg (Z := Z) T q) =
      prod.lift (tensorProductFst T q (W ⟶[SSet.{u}] Z) ≫ T.tensorHom.homEquiv.symm (𝟙 _))
        (tensorProductSnd T q (W ⟶[SSet.{u}] Z)) := by
  have h := mappingProductLeg_homEquiv_symm (Z := Z) T q (𝟙 (W ⟶[SSet.{u}] Z))
  rwa [Category.id_comp] at h

/-- The product leg is natural in the target `Z`. -/
theorem mappingProductLeg_naturality_target {Y Z Z' W V : N} (g : Z ⟶ Z') (q : V ⟶ W ⨯ Y) :
    mappingProductLeg (Z := Z) T q ≫ mapR V (prod.map g (𝟙 Y)) =
      mapR W g ≫ mappingProductLeg (Z := Z') T q := by
  apply T.tensorHom.homEquiv.symm.injective
  have h₁ := T.tensorHom.homEquiv_symm_naturality_three (prod.map g (𝟙 Y))
    (mappingProductLeg (Z := Z) T q)
  have h₂ := mappingProductLeg_homEquiv_symm (Z := Z') T q (mapR W g)
  have h₃ := mappingProductLeg_transpose T (Z := Z) q
  have h₄ := T.tensorHom.homEquiv_symm_naturality_three g (𝟙 (W ⟶[SSet.{u}] Z))
  rw [Category.id_comp] at h₄
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  rw [h₃]
  apply prod.hom_ext
  · simp only [Category.assoc, prod.lift_map, prod.lift_fst]
    exact congrArg (tensorProductFst T q _ ≫ ·) h₄.symm
  · simp only [prod.lift_map, prod.lift_snd, Category.comp_id]
    rfl

/-- The product leg is natural in the supplied presentation. -/
theorem mappingProductLeg_naturality_presentation {Y Y' Z W V V' : N} (k : V ⟶ V')
    (q : V ⟶ W ⨯ Y) (q' : V' ⟶ W ⨯ Y') (y : Y ⟶ Y')
    (hq : k ≫ q' = q ≫ prod.map (𝟙 W) y) :
    mappingProductLeg (Z := Z) T q ≫ mapR V (prod.map (𝟙 Z) y) =
      mappingProductLeg (Z := Z) T q' ≫ mapL k (Z ⨯ Y') := by
  apply T.tensorHom.homEquiv.symm.injective
  have h₁ := T.tensorHom.homEquiv_symm_naturality_three (prod.map (𝟙 Z) y)
    (mappingProductLeg (Z := Z) T q)
  have h₂ := T.tensorHom.homEquiv_symm_naturality_one k (mappingProductLeg (Z := Z) T q')
  have h₃ := mappingProductLeg_transpose T (Z := Z) q
  have h₄ := mappingProductLeg_transpose T (Z := Z) q'
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  rw [h₃, h₄]
  have e₁ : q ≫ prod.fst = k ≫ q' ≫ prod.fst := by
    rw [← Category.assoc, hq, Category.assoc, prod.map_fst, Category.comp_id]
  have e₂ : q ≫ prod.snd ≫ y = k ≫ q' ≫ prod.snd := by
    rw [← Category.assoc k, hq, Category.assoc, prod.map_snd]
  apply prod.hom_ext
  · simp only [Category.assoc, prod.lift_map, prod.lift_fst, Category.comp_id, tensorProductFst]
    rw [← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, ← e₁]
  · simp only [Category.assoc, prod.lift_map, prod.lift_snd, tensorProductSnd]
    rw [e₂, ← Category.assoc ((T.tensor.map k).app _), tensorProjection_naturality_left,
      Category.assoc]

end Leg

/-! ### The simplicial set of lift families -/

section Family

variable {N : Type v} [Category.{u} N] [ModelCategory N] [EnrichedOrdinaryCategory SSet.{u} N]
  (T : SimplicialTensorCotensor (C := N))
  {A : Type u} [PartialOrder A] (d : ModelDiagram A N) (C : N) (W : A ⥤ N)
  (w : W ⟶ d.Y ⋙ prod.functor.obj C)

open StandardWeakExponentialSpan

/-- The pair `(a, b)` of the printed index for `b ≤ a`. -/
abbrev pairIndex {a : A} (b : Low a) : Index A := ⟨(toDual a, b.val), b.property⟩

/-- The edge `(a, b) → (a, b')` of the printed index for `b ≤ b' ≤ a`. -/
abbrev pairEdge {a : A} {b b' : Low a} (hb : b.val ≤ b'.val) : pairIndex b ⟶ pairIndex b' :=
  homOfLE ⟨le_rfl, hb⟩

/-- The values `P(a, b)` on the lower ideal. -/
abbrev familyP (a : A) : Low a ⥤ N where
  obj b := d.P.obj (pairIndex b)
  map g := d.P.map (pairEdge (leOfHom g))
  map_id _ := (congrArg d.P.map (Subsingleton.elim _ _)).trans (d.P.map_id _)
  map_comp _ _ := (congrArg d.P.map (Subsingleton.elim _ _)).trans (d.P.map_comp _ _)

/-- The test diagram `W` on the lower ideal. -/
abbrev familyW (a : A) : Low a ⥤ N where
  obj b := W.obj b.val
  map g := W.map (homOfLE (leOfHom g))
  map_id _ := (congrArg W.map (Subsingleton.elim _ _)).trans (W.map_id _)
  map_comp _ _ := (congrArg W.map (Subsingleton.elim _ _)).trans (W.map_comp _ _)

/-- The products `Z(a) × Y(b)` on the lower ideal. -/
abbrev familyQ (a : A) : Low a ⥤ N where
  obj b := d.Z.obj (op a) ⨯ d.Y.obj b.val
  map g := prod.map (𝟙 _) (d.Y.map (homOfLE (leOfHom g)))
  map_id b := by
    rw [show (homOfLE (leOfHom (𝟙 b)) : b.val ⟶ b.val) = 𝟙 _ from Subsingleton.elim _ _,
      d.Y.map_id, prod.map_id_id]
  map_comp f g := by
    rw [prod.map_map, Category.comp_id, ← d.Y.map_comp]
    rfl

/-- The original projection to the product at `(a, b)`. -/
abbrev proj (a : A) (b : Low a) : d.P.obj (pairIndex b) ⟶ d.Z.obj (op a) ⨯ d.Y.obj b.val :=
  prod.lift (d.fst.app (pairIndex b)) (d.snd.app (pairIndex b))

omit [EnrichedOrdinaryCategory SSet.{u} N] in
theorem proj_naturality (a : A) {b b' : Low a} (hb : b.val ≤ b'.val) :
    d.P.map (pairEdge hb) ≫ proj d a b' =
      proj d a b ≫ prod.map (𝟙 _) (d.Y.map (homOfLE hb)) := by
  rw [prod.lift_map, Category.comp_id]
  apply prod.hom_ext
  · rw [Category.assoc, prod.lift_fst, prod.lift_fst]
    have h := d.fst.naturality (pairEdge (a := a) hb)
    have e : first.map (pairEdge (a := a) hb) = 𝟙 _ := Subsingleton.elim _ _
    rw [Functor.comp_map, e] at h
    erw [d.Z.map_id, Category.comp_id] at h
    exact h
  · rw [Category.assoc, prod.lift_snd, prod.lift_snd]
    exact d.snd.naturality (pairEdge (a := a) hb)

/-- The original projections to the products, on the lower ideal. -/
@[expose] def familyProj (a : A) : familyP d a ⟶ familyQ d a where
  app b := proj d a b
  naturality _ _ g := proj_naturality d a (leOfHom g)

/-- The product leg at `b ≤ a`, restricting a map out of `C` along the original
presentation `W(b) → C × Y(b)`. -/
abbrev familyLeg (a : A) (b : Low a) :
    ((eHomFunctor SSet.{u} N).obj (op C)).obj (d.Z.obj (op a)) ⟶
      ((eHomFunctor SSet.{u} N).obj (op (W.obj b.val))).obj (d.Z.obj (op a) ⨯ d.Y.obj b.val) :=
  mappingProductLeg (Z := d.Z.obj (op a)) T (w.app b.val)

theorem familyLeg_naturality (a : A) {b b' : Low a} (hb : b.val ≤ b'.val) :
    familyLeg T d C W w a b ≫ mapR (W.obj b.val) (prod.map (𝟙 _) (d.Y.map (homOfLE hb))) =
      familyLeg T d C W w a b' ≫ mapL (W.map (homOfLE hb)) (d.Z.obj (op a) ⨯ d.Y.obj b'.val) :=
  mappingProductLeg_naturality_presentation T (W.map (homOfLE hb)) (w.app b.val) (w.app b'.val)
    (d.Y.map (homOfLE hb)) (w.naturality (homOfLE hb))

/-- **The lift families on the lower ideal.** An `n`-simplex is a map
`C ⊗ Δ[n] → Z(a)` and a family `W(b) ⊗ Δ[n] → P(a, b)`, natural in `b ≤ a`, lying
over the original projections to `Z(a) × Y(b)`. -/
@[expose] def familyObj (a : A) : SSet.{u} where
  obj n := {x : (((eHomFunctor SSet.{u} N).obj (op C)).obj (d.Z.obj (op a))).obj n ×
      ((b : Low a) → (((eHomFunctor SSet.{u} N).obj (op (W.obj b.val))).obj
        (d.P.obj (pairIndex b))).obj n) //
    (∀ (b b' : Low a) (hb : b.val ≤ b'.val),
      (mapR (W.obj b.val) (d.P.map (pairEdge hb))).app n (x.2 b) =
        (mapL (W.map (homOfLE hb)) (d.P.obj (pairIndex b'))).app n (x.2 b')) ∧
    ∀ b, (familyLeg T d C W w a b).app n x.1 = (mapR (W.obj b.val) (proj d a b)).app n (x.2 b)}
  map θ := TypeCat.ofHom fun x ↦
    ⟨((((eHomFunctor SSet.{u} N).obj (op C)).obj (d.Z.obj (op a))).map θ x.1.1,
      fun b ↦ (((eHomFunctor SSet.{u} N).obj (op (W.obj b.val))).obj
        (d.P.obj (pairIndex b))).map θ (x.1.2 b)), by
    refine ⟨fun b b' hb ↦ ?_, fun b ↦ ?_⟩
    · dsimp only
      erw [NatTrans.naturality_apply, NatTrans.naturality_apply]
      exact congrArg _ (x.2.1 b b' hb)
    · dsimp only
      erw [NatTrans.naturality_apply, NatTrans.naturality_apply]
      exact congrArg _ (x.2.2 b)⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · simp
    · funext b
      simp
  map_comp θ θ' := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · simp
    · funext b
      simp

/-- The map part of a lift family. -/
@[expose] def familyBase (a : A) :
    familyObj T d C W w a ⟶ ((eHomFunctor SSet.{u} N).obj (op C)).obj (d.Z.obj (op a)) where
  app n := TypeCat.ofHom fun x ↦ x.1.1

/-- The component of a lift family at `b ≤ a`. -/
@[expose] def familyComponent (a : A) (b : Low a) :
    familyObj T d C W w a ⟶
      ((eHomFunctor SSet.{u} N).obj (op (W.obj b.val))).obj (d.P.obj (pairIndex b)) where
  app n := TypeCat.ofHom fun x ↦ x.1.2 b

theorem familyComponent_naturality (a : A) {b b' : Low a} (hb : b.val ≤ b'.val) :
    familyComponent T d C W w a b ≫ mapR (W.obj b.val) (d.P.map (pairEdge hb)) =
      familyComponent T d C W w a b' ≫ mapL (W.map (homOfLE hb)) (d.P.obj (pairIndex b')) := by
  ext n x
  exact x.2.1 b b' hb

theorem familyBase_leg (a : A) (b : Low a) :
    familyBase T d C W w a ≫ familyLeg T d C W w a b =
      familyComponent T d C W w a b ≫ mapR (W.obj b.val) (proj d a b) := by
  ext n x
  exact x.2.2 b

/-- Assemble maps into the lift families. -/
@[expose] def familyLift (a : A) {K : SSet.{u}}
    (f : K ⟶ ((eHomFunctor SSet.{u} N).obj (op C)).obj (d.Z.obj (op a)))
    (h : ∀ b : Low a,
      K ⟶ ((eHomFunctor SSet.{u} N).obj (op (W.obj b.val))).obj (d.P.obj (pairIndex b)))
    (hnat : ∀ (b b' : Low a) (hb : b.val ≤ b'.val),
      h b ≫ mapR (W.obj b.val) (d.P.map (pairEdge hb)) =
        h b' ≫ mapL (W.map (homOfLE hb)) (d.P.obj (pairIndex b')))
    (hleg : ∀ b, f ≫ familyLeg T d C W w a b = h b ≫ mapR (W.obj b.val) (proj d a b)) :
    K ⟶ familyObj T d C W w a where
  app n := TypeCat.ofHom fun k ↦ ⟨(f.app n k, fun b ↦ (h b).app n k),
    fun b b' hb ↦ ConcreteCategory.congr_hom (congr_app (hnat b b' hb) n) k,
    fun b ↦ ConcreteCategory.congr_hom (congr_app (hleg b) n) k⟩
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    intro k
    apply Subtype.ext
    apply Prod.ext
    · exact NatTrans.naturality_apply f θ k
    · funext b
      exact NatTrans.naturality_apply (h b) θ k

@[simp]
theorem familyLift_base (a : A) {K : SSet.{u}}
    (f : K ⟶ ((eHomFunctor SSet.{u} N).obj (op C)).obj (d.Z.obj (op a))) h hnat hleg :
    familyLift T d C W w a f h hnat hleg ≫ familyBase T d C W w a = f := rfl

@[simp]
theorem familyLift_component (a : A) {K : SSet.{u}}
    (f : K ⟶ ((eHomFunctor SSet.{u} N).obj (op C)).obj (d.Z.obj (op a))) h hnat hleg
    (b : Low a) :
    familyLift T d C W w a f h hnat hleg ≫ familyComponent T d C W w a b = h b := rfl

theorem family_hom_ext (a : A) {K : SSet.{u}} {x y : K ⟶ familyObj T d C W w a}
    (h₀ : x ≫ familyBase T d C W w a = y ≫ familyBase T d C W w a)
    (h : ∀ b, x ≫ familyComponent T d C W w a b = y ≫ familyComponent T d C W w a b) :
    x = y := by
  ext n k
  apply Subtype.ext
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (congr_app h₀ n) k
  · funext b
    exact ConcreteCategory.congr_hom (congr_app (h b) n) k

end Family

/-! ### Functoriality in the vertex -/

section Functoriality

variable {N : Type v} [Category.{u} N] [ModelCategory N] [EnrichedOrdinaryCategory SSet.{u} N]
  (T : SimplicialTensorCotensor (C := N))
  {A : Type u} [PartialOrder A] (d : ModelDiagram A N) (C : N) (W : A ⥤ N)
  (w : W ⟶ d.Y ⋙ prod.functor.obj C)

open StandardWeakExponentialSpan

/-- The element of the larger lower ideal. -/
abbrev lowLift {a a' : A} (h : a' ≤ a) (b : Low a') : Low a := ⟨b.val, b.property.trans h⟩

/-- The edge `(a, b) → (a', b)` of the printed index, for `b ≤ a' ≤ a`. -/
abbrev pairRestrict {a a' : A} (h : a' ≤ a) (b : Low a') : pairIndex (lowLift h b) ⟶ pairIndex b :=
  homOfLE ⟨h, le_rfl⟩

omit [EnrichedOrdinaryCategory SSet.{u} N] in
theorem proj_restrict {a a' : A} (h : a' ≤ a) (b : Low a') :
    d.P.map (pairRestrict h b) ≫ proj d a' b =
      proj d a (lowLift h b) ≫ prod.map (d.Z.map (homOfLE h).op) (𝟙 _) := by
  rw [prod.lift_map]
  apply prod.hom_ext
  · rw [Category.assoc, prod.lift_fst, prod.lift_fst]
    exact d.fst.naturality (pairRestrict h b)
  · rw [Category.assoc, prod.lift_snd, prod.lift_snd, Category.comp_id]
    have e := d.snd.naturality (pairRestrict h b)
    have e' : second.map (pairRestrict h b) = 𝟙 _ := Subsingleton.elim _ _
    rw [Functor.comp_map, e', CategoryTheory.Functor.map_id] at e
    exact e.trans (Category.comp_id _)

/-- The original evaluation at an index. -/
abbrev evalAt (i : Index A) : d.P.obj i ⟶ d.X := d.eval.app i

omit [ModelCategory N] [EnrichedOrdinaryCategory SSet.{u} N] in
theorem eval_map {i j : Index A} (f : i ⟶ j) : d.P.map f ≫ evalAt d j = evalAt d i :=
  (d.eval.naturality f).trans (Category.comp_id _)

/-- Restriction of the lift families along `a' ≤ a`. -/
@[expose] def familyMap {a a' : A} (h : a' ≤ a) :
    familyObj T d C W w a ⟶ familyObj T d C W w a' :=
  familyLift T d C W w a' (familyBase T d C W w a ≫ mapR C (d.Z.map (homOfLE h).op))
    (fun b ↦ familyComponent T d C W w a (lowLift h b) ≫
      mapR (W.obj b.val) (d.P.map (pairRestrict h b)))
    (by
      intro b b' hb
      have e₂ := familyComponent_naturality T d C W w a (b := lowLift h b) (b' := lowLift h b') hb
      have e₃ : pairRestrict h b ≫ pairEdge (a := a') hb =
          pairEdge (a := a) (b := lowLift h b) (b' := lowLift h b') hb ≫ pairRestrict h b' :=
        Subsingleton.elim _ _
      rw [Category.assoc, ← mapR_comp, ← d.P.map_comp, e₃, d.P.map_comp, mapR_comp,
        ← Category.assoc, e₂, Category.assoc, mapL_mapR, Category.assoc])
    (by
      intro b
      have e : familyLeg T d C W w a (lowLift h b) ≫
          mapR (W.obj b.val) (prod.map (d.Z.map (homOfLE h).op) (𝟙 (d.Y.obj b.val))) =
            mapR C (d.Z.map (homOfLE h).op) ≫ familyLeg T d C W w a' b :=
        mappingProductLeg_naturality_target T (d.Z.map (homOfLE h).op) (w.app b.val)
      have e₂ := familyBase_leg T d C W w a (lowLift h b)
      rw [Category.assoc, ← e, ← Category.assoc, e₂, Category.assoc, Category.assoc,
        ← mapR_comp, ← mapR_comp, proj_restrict])

@[simp]
theorem familyMap_base {a a' : A} (h : a' ≤ a) :
    familyMap T d C W w h ≫ familyBase T d C W w a' =
      familyBase T d C W w a ≫ mapR C (d.Z.map (homOfLE h).op) := rfl

@[simp]
theorem familyMap_component {a a' : A} (h : a' ≤ a) (b : Low a') :
    familyMap T d C W w h ≫ familyComponent T d C W w a' b =
      familyComponent T d C W w a (lowLift h b) ≫
        mapR (W.obj b.val) (d.P.map (pairRestrict h b)) := rfl

/-- **The lift families as a diagram** `H : Aᵒᵖ ⥤ SSet`. -/
@[expose] def family : Aᵒᵖ ⥤ SSet.{u} where
  obj a := familyObj T d C W w a.unop
  map f := familyMap T d C W w (leOfHom f.unop)
  map_id a := by
    apply family_hom_ext
    · rw [familyMap_base, Category.id_comp,
        show (homOfLE (leOfHom (𝟙 a).unop)).op = 𝟙 (op a.unop) from Subsingleton.elim _ _,
        d.Z.map_id, mapR_id, Category.comp_id]
    · intro b
      rw [familyMap_component, Category.id_comp,
        show pairRestrict (leOfHom (𝟙 a).unop) b = 𝟙 (pairIndex b) from Subsingleton.elim _ _,
        d.P.map_id, mapR_id, Category.comp_id]
  map_comp {a a' a''} f g := by
    apply family_hom_ext
    · rw [familyMap_base, Category.assoc, familyMap_base, ← Category.assoc, familyMap_base,
        Category.assoc, ← mapR_comp, ← d.Z.map_comp]
      congr 3
    · intro b
      rw [familyMap_component, Category.assoc, familyMap_component, ← Category.assoc,
        familyMap_component, Category.assoc, ← mapR_comp, ← d.P.map_comp]
      congr 3

/-- **The projection** `α : H → Map(C, Z(-))`. -/
@[expose] def familyAlpha : family T d C W w ⟶ d.Z ⋙ (eHomFunctor SSet.{u} N).obj (op C) where
  app a := familyBase T d C W w a.unop
  naturality _ _ _ := rfl

/-- The diagonal vertex of a lower ideal. -/
abbrev lowTop (a : A) : Low a := ⟨a, le_rfl⟩

/-- **The evaluation** `β : H → Map(W(-), X)`. -/
@[expose] def familyBeta :
    family T d C W w ⟶ W.op ⋙ (eHomFunctor SSet.{u} N).flip.obj d.X where
  app a := familyComponent T d C W w a.unop (lowTop a.unop) ≫
    mapR (W.obj a.unop) (evalAt d (pairIndex (lowTop a.unop)))
  naturality {a a'} f := by
    have h : a'.unop ≤ a.unop := leOfHom f.unop
    have e₂ := familyComponent_naturality T d C W w a.unop
      (b := lowLift h (lowTop a'.unop)) (b' := lowTop a.unop) h
    change familyMap T d C W w h ≫ familyComponent T d C W w a'.unop (lowTop a'.unop) ≫
        mapR (W.obj a'.unop) (evalAt d (pairIndex (lowTop a'.unop))) =
      (familyComponent T d C W w a.unop (lowTop a.unop) ≫
        mapR (W.obj a.unop) (evalAt d (pairIndex (lowTop a.unop)))) ≫
        mapL (W.map (homOfLE h)) d.X
    rw [← Category.assoc, familyMap_component, Category.assoc, ← mapR_comp, eval_map,
      Category.assoc, ← mapL_mapR, ← Category.assoc, ← e₂, Category.assoc, ← mapR_comp,
      eval_map]

theorem familyBeta_app (a : Aᵒᵖ) :
    (familyBeta T d C W w).app a = familyComponent T d C W w a.unop (lowTop a.unop) ≫
      mapR (W.obj a.unop) (evalAt d (pairIndex (lowTop a.unop))) := rfl

end Functoriality

/-! ### The trivial fibration onto the maps out of `C` -/

section TrivialFibration

variable {N : Type v} [Category.{u} N] [ModelCategory N] [EnrichedOrdinaryCategory SSet.{u} N]
  [HasColimitsOfSize.{u, u} N] [HasLimitsOfSize.{u, u} N]
  (T : SimplicialTensorCotensor (C := N)) (hT : T.IsModelCompatible)
  {A : Type u} [PartialOrder A] (d : ModelDiagram A N) (C : N) (W : A ⥤ N)
  (w : W ⟶ d.Y ⋙ prod.functor.obj C)

attribute [local instance] kanQuillenModelCategory

include hT in
/-- **The projection of the lift families is a trivial Kan fibration.** The lifting
problem against a monomorphism `K → L` is the projective lifting problem of the
tensored test diagram `W ⊗ (K → L)` against the original projections
`P(a, b) → Z(a) × Y(b)` on the lower ideal. -/
theorem familyBase_trivialFibration (hW : ProjectivelyCofibrant W)
    (hp : ∀ i, trivialFibrations N (prod.lift (d.fst.app i) (d.snd.app i))) (a : A) :
    trivialFibrations SSet.{u} (familyBase T d C W w a) := by
  rw [← cofibrations_rlp]
  intro K L j hj
  have : Mono j := (SSet.modelCategoryQuillen.cofibration_iff j).1 ((cofibration_iff j).2 hj)
  constructor
  intro t fL sq
  have hW' : ProjectivelyCofibrant (familyW W a) := projectivelyCofibrant_restrictLow a hW
  let u : familyW W a ⋙ T.tensor.flip.obj K ⟶ familyP d a :=
    { app := fun b ↦ T.tensorHom.homEquiv.symm (t ≫ familyComponent T d C W w a b)
      naturality := fun b b' g ↦
        ((T.tensorHom.homEquiv_symm_naturality_one (W.map (homOfLE (leOfHom g)))
          (t ≫ familyComponent T d C W w a b')).symm.trans
          (congrArg T.tensorHom.homEquiv.symm (by
            rw [Category.assoc, Category.assoc, familyComponent_naturality]))).trans
          (T.tensorHom.homEquiv_symm_naturality_three (d.P.map (pairEdge (leOfHom g)))
            (t ≫ familyComponent T d C W w a b)) }
  let v : familyW W a ⋙ T.tensor.flip.obj L ⟶ familyQ d a :=
    { app := fun b ↦ T.tensorHom.homEquiv.symm (fL ≫ familyLeg T d C W w a b)
      naturality := fun b b' g ↦
        ((T.tensorHom.homEquiv_symm_naturality_one (W.map (homOfLE (leOfHom g)))
          (fL ≫ familyLeg T d C W w a b')).symm.trans
          (congrArg T.tensorHom.homEquiv.symm (by
            rw [Category.assoc, Category.assoc, familyLeg_naturality]))).trans
          (T.tensorHom.homEquiv_symm_naturality_three
            (prod.map (𝟙 _) (d.Y.map (homOfLE (leOfHom g))))
            (fL ≫ familyLeg T d C W w a b)) }
  have huv : u ≫ familyProj d a =
      Functor.whiskerLeft (familyW W a) (T.tensor.flip.map j) ≫ v := by
    apply NatTrans.ext
    funext b
    have e : (t ≫ familyComponent T d C W w a b) ≫ mapR (W.obj b.val) (proj d a b) =
        j ≫ fL ≫ familyLeg T d C W w a b := by
      rw [Category.assoc, ← familyBase_leg, ← Category.assoc, sq.w, Category.assoc]
    exact (T.tensorHom.homEquiv_symm_naturality_three (proj d a b) _).symm.trans
      ((congrArg T.tensorHom.homEquiv.symm e).trans
        (T.tensorHom.homEquiv_symm_naturality_two j _))
  obtain ⟨l, hl₁, hl₂⟩ := exists_tensorDiagram_lift T hT hW' j (familyProj d a)
    (fun b ↦ hp _) u v huv
  have hl₁' (b : Low a) : (T.tensor.obj (W.obj b.val)).map j ≫ l.app b = u.app b :=
    NatTrans.congr_app hl₁ b
  have hl₂' (b : Low a) : l.app b ≫ proj d a b = v.app b := NatTrans.congr_app hl₂ b
  have hnat : ∀ (b b' : Low a) (hb : b.val ≤ b'.val),
      T.tensorHom.homEquiv (l.app b) ≫ mapR (W.obj b.val) (d.P.map (pairEdge hb)) =
        T.tensorHom.homEquiv (l.app b') ≫ mapL (W.map (homOfLE hb)) (d.P.obj (pairIndex b')) := by
    intro b b' hb
    exact (T.tensorHom.homEquiv_naturality_three _ _).symm.trans
      ((congrArg T.tensorHom.homEquiv (l.naturality (homOfLE hb)).symm).trans
        (T.tensorHom.homEquiv_naturality_one _ _))
  have hleg : ∀ b, fL ≫ familyLeg T d C W w a b =
      T.tensorHom.homEquiv (l.app b) ≫ mapR (W.obj b.val) (proj d a b) := by
    intro b
    refine Eq.trans ?_ (T.tensorHom.homEquiv_naturality_three (proj d a b) (l.app b))
    rw [hl₂']
    exact (Equiv.apply_symm_apply _ _).symm
  let lift := familyLift T d C W w a fL (fun b ↦ T.tensorHom.homEquiv (l.app b)) hnat hleg
  have hfac : j ≫ lift = t := by
    apply family_hom_ext
    · rw [Category.assoc, familyLift_base]
      exact sq.w.symm
    · intro b
      rw [Category.assoc, familyLift_component]
      refine (T.tensorHom.homEquiv_naturality_two j (l.app b)).symm.trans ?_
      rw [hl₁']
      exact Equiv.apply_symm_apply _ _
  exact ⟨⟨⟨lift, hfac, rfl⟩⟩⟩

end TrivialFibration


end

end HigherToposTheory.WeakExponentialLimit
