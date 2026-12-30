module

public import HigherToposTheory.Chapter4.JoinParameterComparison
public import HigherToposTheory.Chapter4.ColimitSectionCriterion
public import HigherToposTheory.Chapter4.Cofinality
import all HigherToposTheory.Chapter4.ColimitSectionCriterion
public import HigherToposTheory.Chapter4.SectionSpaceGluing
public import HigherToposTheory.Chapter2.RelativeUndercategories
import LeanFormalizations.Quasicategories.CofinalComposition

/-!
# Natural comparison of the two join mapping objects

The comparison from HTT Lemma 4.1.1.5 is natural in the two diagram shapes
and the ambient simplicial set. We use the common cylinder object to obtain
the isomorphism in the Kan homotopy category and retain the actual restrictions
in the vertex specialization used in Proposition 4.1.1.7.

See [HTT, April 2017, printed pp. 225–226](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=243)
for Remark 4.1.1.6 and the application.
-/

public section

open CategoryTheory MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {K L C K' L' C' : SSet.{u}} (p : K ⟶ C) (q : L ⟶ C)

private theorem cylinderEndpoint_whisker {A B : SSet.{u}}
    (i : Fin 2) (f : A ⟶ B) :
    leftCylinderEndpoint i A ≫ Δ[1] ◁ f = f ≫ leftCylinderEndpoint i B := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]

section Changes

variable (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C')
  {p' : K' ⟶ C'} {q' : L' ⟶ C'} (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q')

/-- Change both diagram shapes by restriction and the target by postcomposition. -/
def joinLeftMappingChange : joinLeftMapping p q ⟶ joinLeftMapping p' q' := by
  let T := joinLeftMapping p q
  let f := joinLeftMappingHomEquiv p q T (𝟙 T)
  refine (joinLeftMappingHomEquiv _ _ T).symm
    ⟨(simplicialJoinBifunctor.map ((𝟙 T ⊗ₘ a) ×ₘ b)) ≫ f.val ≫ c, ?_, ?_⟩
  · rw [← Category.assoc, simplicialJoinInl_naturality]
    simp only [Category.assoc, reassoc_of% f.property.1, CartesianMonoidalCategory.tensorHom_snd_assoc, hp]
  · rw [← Category.assoc, simplicialJoinInr_naturality]
    simp only [Category.assoc, reassoc_of% f.property.2, hq]

private theorem joinLeftMappingChange_probe {T : SSet.{u}} (t : T ⟶ joinLeftMapping p q) :
    (joinLeftMappingHomEquiv _ _ T (t ≫ joinLeftMappingChange p q a b c hp hq)).val =
      (simplicialJoinBifunctor.map ((𝟙 T ⊗ₘ a) ×ₘ b)) ≫ (joinLeftMappingHomEquiv p q T t).val ≫ c := by
  rw [joinLeftMappingHomEquiv_naturality]
  conv_rhs => rw [← Category.comp_id t, joinLeftMappingHomEquiv_naturality]
  unfold joinLeftMappingChange
  rw [Equiv.apply_symm_apply]
  simp only [Category.assoc]
  have h₁ : (simplicialJoinBifunctor.map ((t ▷ K') ×ₘ 𝟙 L')) ≫
      (simplicialJoinBifunctor.map ((𝟙 (joinLeftMapping p q) ⊗ₘ a) ×ₘ b)) = simplicialJoinBifunctor.map ((t ⊗ₘ a) ×ₘ b) := by
    rw [← Functor.map_comp]
    congr 1
  have h₂ : (simplicialJoinBifunctor.map ((𝟙 T ⊗ₘ a) ×ₘ b)) ≫ (simplicialJoinBifunctor.map ((t ▷ K) ×ₘ 𝟙 L)) =
      simplicialJoinBifunctor.map ((t ⊗ₘ a) ×ₘ b) := by
    rw [← Functor.map_comp]
    congr 1
  rw [reassoc_of% h₁, reassoc_of% h₂]

/-- Read change of shape and postcomposition on the extensions represented by the
left-parameter mapping object. -/
theorem joinLeftMappingHomEquiv_change {T : SSet.{u}} (t : T ⟶ joinLeftMapping p q) :
    (joinLeftMappingHomEquiv _ _ T (t ≫ joinLeftMappingChange p q a b c hp hq)).val =
      simplicialJoinBifunctor.map ((𝟙 T ⊗ₘ a) ×ₘ b) ≫
        (joinLeftMappingHomEquiv p q T t).val ≫ c :=
  joinLeftMappingChange_probe p q a b c hp hq t

/-- Change both diagram shapes by restriction and the target by postcomposition. -/
def joinRightMappingChange : joinRightMapping p q ⟶ joinRightMapping p' q' := by
  let T := joinRightMapping p q
  let f := joinRightMappingHomEquiv p q T (𝟙 T)
  refine (joinRightMappingHomEquiv _ _ T).symm
    ⟨(simplicialJoinBifunctor.map (a ×ₘ (𝟙 T ⊗ₘ b))) ≫ f.val ≫ c, ?_, ?_⟩
  · rw [← Category.assoc, simplicialJoinInl_naturality]
    simp only [Category.assoc, reassoc_of% f.property.1, hp]
  · rw [← Category.assoc, simplicialJoinInr_naturality]
    simp only [Category.assoc, reassoc_of% f.property.2, CartesianMonoidalCategory.tensorHom_snd_assoc, hq]

private theorem joinRightMappingChange_probe {T : SSet.{u}} (t : T ⟶ joinRightMapping p q) :
    (joinRightMappingHomEquiv _ _ T (t ≫ joinRightMappingChange p q a b c hp hq)).val =
      (simplicialJoinBifunctor.map (a ×ₘ (𝟙 T ⊗ₘ b))) ≫ (joinRightMappingHomEquiv p q T t).val ≫ c := by
  rw [joinRightMappingHomEquiv_naturality]
  conv_rhs => rw [← Category.comp_id t, joinRightMappingHomEquiv_naturality]
  unfold joinRightMappingChange
  rw [Equiv.apply_symm_apply]
  simp only [Category.assoc]
  have h₁ : (simplicialJoinBifunctor.map (𝟙 K' ×ₘ (t ▷ L'))) ≫
      (simplicialJoinBifunctor.map (a ×ₘ (𝟙 (joinRightMapping p q) ⊗ₘ b))) = simplicialJoinBifunctor.map (a ×ₘ (t ⊗ₘ b)) := by
    rw [← Functor.map_comp]
    congr 1
  have h₂ : (simplicialJoinBifunctor.map (a ×ₘ (𝟙 T ⊗ₘ b))) ≫ (simplicialJoinBifunctor.map (𝟙 K ×ₘ (t ▷ L))) =
      simplicialJoinBifunctor.map (a ×ₘ (t ⊗ₘ b)) := by
    rw [← Functor.map_comp]
    congr 1
  rw [reassoc_of% h₁, reassoc_of% h₂]

/-- Right-parameter join restriction is actual restriction of sections. -/
theorem joinRightMappingChange_eq_sectionSpaceRestrictTo (i : L' ⟶ L)
    {q' : L' ⟶ C} (h : i ≫ q = q') :
    joinRightMappingChange p q (𝟙 K) i (𝟙 C)
      ((Category.id_comp _).trans (Category.comp_id _)) ((Category.comp_id _).trans h) =
      sectionSpaceRestrictTo (simplicialUndercategoryProjection p) i h := by
  let T := joinRightMapping p q
  apply (joinRightMappingHomEquiv p q' T).injective
  apply Subtype.ext
  rw [← Category.id_comp (joinRightMappingChange p q _ _ _ _ _),
    joinRightMappingChange_probe, Category.comp_id, joinRightMappingHomEquiv_sectionFamily,
    ← Category.id_comp (sectionSpaceRestrictTo _ _ _),
    joinRightMappingHomEquiv_sectionFamily, sectionSpaceHomEquiv_restrictTo,
    simplicialUndercategoryHomEquiv_naturality]
  simp only [← Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id, id_tensorHom]
  rw [BraidedCategory.braiding_naturality_right]

/-- Ambient postcomposition acts on the underlying representable section families
by the actual map of undercategories. -/
theorem joinRightMappingChange_comp_sectionFamily {D : SSet.{u}} (F : C ⟶ D)
    {p' : K ⟶ D} {q' : L ⟶ D}
    (hp : p ≫ F = p') (hq : q ≫ F = q') {T : SSet.{u}}
    (f : T ⟶ joinRightMapping p q) :
    (sectionSpaceHomEquiv (simplicialUndercategoryProjection p') q' T
      (f ≫ joinRightMappingChange p q (𝟙 K) (𝟙 L) F
        ((Category.id_comp _).trans hp) ((Category.id_comp _).trans hq))).val =
      (sectionSpaceHomEquiv (simplicialUndercategoryProjection p) q T f).val ≫
        simplicialUndercategoryChange p (𝟙 K) F ((Category.id_comp _).trans hp) := by
  apply (simplicialUndercategoryHomEquiv p' (L ⊗ T)).injective
  apply Subtype.ext
  let j := simplicialJoinBifunctor.map (𝟙 K ×ₘ (β_ T L).hom)
  let : IsIso j := (simplicialJoinBifunctor.mapIso ((Iso.refl K).prod (β_ T L))).isIso_hom
  apply (cancel_epi j).1
  change j ≫ (simplicialUndercategoryHomEquiv p' _ _).val = _
  rw [← joinRightMappingHomEquiv_sectionFamily, joinRightMappingChange_probe,
    simplicialUndercategoryHomEquiv_change, joinRightMappingHomEquiv_sectionFamily]
  dsimp only [j]
  have hL : simplicialJoinBifunctor.map (𝟙 K ×ₘ 𝟙 (T ⊗ L)) = 𝟙 _ :=
    simplicialJoinBifunctor.map_id (K, T ⊗ L)
  have hR : simplicialJoinBifunctor.map (𝟙 K ×ₘ 𝟙 (L ⊗ T)) = 𝟙 _ :=
    simplicialJoinBifunctor.map_id (K, L ⊗ T)
  rw [tensorHom_id, id_whiskerRight, hL, Category.id_comp, hR, Category.id_comp, Category.assoc]

/-- Change both diagram shapes by restriction and the target by postcomposition. -/
def joinMappingComparisonTargetChange : joinMappingComparisonTarget p q ⟶ joinMappingComparisonTarget p' q' := by
  let T := joinMappingComparisonTarget p q
  let f := joinMappingComparisonTargetHomEquiv p q T (𝟙 T)
  refine (joinMappingComparisonTargetHomEquiv _ _ T).symm
    ⟨(Δ[1] ◁ ((a ⊗ₘ b) ⊗ₘ 𝟙 T)) ≫ f.val ≫ c, ?_, ?_⟩
  · rw [← Category.assoc, cylinderEndpoint_whisker]
    simp only [Category.assoc, reassoc_of% f.property.1, CartesianMonoidalCategory.tensorHom_fst_assoc, hp]
  · rw [← Category.assoc, cylinderEndpoint_whisker]
    simp only [Category.assoc, reassoc_of% f.property.2, CartesianMonoidalCategory.tensorHom_fst_assoc, CartesianMonoidalCategory.tensorHom_snd_assoc, hq]

private theorem joinMappingComparisonTargetChange_probe {T : SSet.{u}} (t : T ⟶ joinMappingComparisonTarget p q) :
    (joinMappingComparisonTargetHomEquiv _ _ T (t ≫ joinMappingComparisonTargetChange p q a b c hp hq)).val =
      (Δ[1] ◁ ((a ⊗ₘ b) ⊗ₘ 𝟙 T)) ≫ (joinMappingComparisonTargetHomEquiv p q T t).val ≫ c := by
  rw [joinMappingComparisonTargetHomEquiv_naturality]
  conv_rhs => rw [← Category.comp_id t, joinMappingComparisonTargetHomEquiv_naturality]
  unfold joinMappingComparisonTargetChange
  rw [Equiv.apply_symm_apply]
  simp only [Category.assoc]
  have h₁ : (Δ[1] ◁ ((K' ⊗ L') ◁ t)) ≫
      (Δ[1] ◁ ((a ⊗ₘ b) ⊗ₘ 𝟙 (joinMappingComparisonTarget p q))) = Δ[1] ◁ ((a ⊗ₘ b) ⊗ₘ t) := by
    rw [← whiskerLeft_comp]
    congr 1
  have h₂ : (Δ[1] ◁ ((a ⊗ₘ b) ⊗ₘ 𝟙 T)) ≫ (Δ[1] ◁ ((K ⊗ L) ◁ t)) =
      Δ[1] ◁ ((a ⊗ₘ b) ⊗ₘ t) := by
    rw [← whiskerLeft_comp]
    congr 1
  rw [reassoc_of% h₁, reassoc_of% h₂]

/-- The two actual comparison maps commute with simultaneous change of the diagrams. -/
theorem joinMappingComparison_change :
    joinLeftMappingChange p q a b c hp hq ≫ joinLeftMappingComparison _ _ =
      joinLeftMappingComparison p q ≫ joinMappingComparisonTargetChange p q a b c hp hq ∧
    joinRightMappingChange p q a b c hp hq ≫ joinRightMappingToCommon _ _ =
      joinRightMappingToCommon p q ≫ joinMappingComparisonTargetChange p q a b c hp hq := by
  constructor
  · let T := joinLeftMapping p q
    apply (joinMappingComparisonTargetHomEquiv _ _ T).injective
    apply Subtype.ext
    rw [joinLeftMappingComparison_homEquiv,
      ← Category.id_comp (joinLeftMappingChange p q a b c hp hq), joinLeftMappingChange_probe,
      joinMappingComparisonTargetChange_probe,
      ← Category.id_comp (joinLeftMappingComparison p q), joinLeftMappingComparison_homEquiv]
    simp only [← Category.assoc, joinLeftMappingCylinder_naturality]
  · let T := joinRightMapping p q
    apply (joinMappingComparisonTargetHomEquiv _ _ T).injective
    apply Subtype.ext
    rw [joinRightMappingToCommon_homEquiv,
      ← Category.id_comp (joinRightMappingChange p q a b c hp hq), joinRightMappingChange_probe,
      joinMappingComparisonTargetChange_probe,
      ← Category.id_comp (joinRightMappingToCommon p q), joinRightMappingToCommon_homEquiv]
    simp only [← Category.assoc, joinRightMappingCylinder_naturality]

@[simp]
theorem joinLeftMappingChange_id :
    joinLeftMappingChange p q (𝟙 K) (𝟙 L) (𝟙 C)
      (p' := p) (q' := q) (by simp) (by simp) = 𝟙 _ := by
  let T := joinLeftMapping p q
  apply (joinLeftMappingHomEquiv p q T).injective
  apply Subtype.ext
  rw [← Category.id_comp (joinLeftMappingChange p q (𝟙 K) (𝟙 L) (𝟙 C)
    (p' := p) (q' := q) (by simp) (by simp)), joinLeftMappingChange_probe]
  simp only [tensorHom_id, id_whiskerRight, ← prod_id, Category.comp_id]
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

theorem joinLeftMappingChange_comp {K'' L'' C'' : SSet.{u}}
    (a' : K'' ⟶ K') (b' : L'' ⟶ L') (c' : C' ⟶ C'')
    {p'' : K'' ⟶ C''} {q'' : L'' ⟶ C''}
    (hp' : a' ≫ p' ≫ c' = p'') (hq' : b' ≫ q' ≫ c' = q'') :
    joinLeftMappingChange p q a b c hp hq ≫ joinLeftMappingChange p' q' a' b' c' hp' hq' =
      joinLeftMappingChange p q (a' ≫ a) (b' ≫ b) (c ≫ c')
        (by simpa only [Category.assoc, reassoc_of% hp] using hp')
        (by simpa only [Category.assoc, reassoc_of% hq] using hq') := by
  let T := joinLeftMapping p q
  apply (joinLeftMappingHomEquiv p'' q'' T).injective
  apply Subtype.ext
  rw [joinLeftMappingChange_probe, ← Category.id_comp (joinLeftMappingChange p q a b c hp hq),
    joinLeftMappingChange_probe]
  conv_rhs => rw [← Category.id_comp (joinLeftMappingChange p q (a' ≫ a) (b' ≫ b) (c ≫ c')
    (p' := p'') (q' := q'')
    (by simpa only [Category.assoc, reassoc_of% hp] using hp')
    (by simpa only [Category.assoc, reassoc_of% hq] using hq')), joinLeftMappingChange_probe]
  simp only [← Category.assoc]
  rw [← Functor.map_comp]
  simp only [prod_comp, tensorHom_comp_tensorHom, Category.id_comp]

@[simp]
theorem joinRightMappingChange_id :
    joinRightMappingChange p q (𝟙 K) (𝟙 L) (𝟙 C)
      (p' := p) (q' := q) (by simp) (by simp) = 𝟙 _ := by
  let T := joinRightMapping p q
  apply (joinRightMappingHomEquiv p q T).injective
  apply Subtype.ext
  rw [← Category.id_comp (joinRightMappingChange p q (𝟙 K) (𝟙 L) (𝟙 C)
    (p' := p) (q' := q) (by simp) (by simp)), joinRightMappingChange_probe]
  simp only [tensorHom_id, id_whiskerRight, ← prod_id, Category.comp_id]
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

theorem joinRightMappingChange_comp {K'' L'' C'' : SSet.{u}}
    (a' : K'' ⟶ K') (b' : L'' ⟶ L') (c' : C' ⟶ C'')
    {p'' : K'' ⟶ C''} {q'' : L'' ⟶ C''}
    (hp' : a' ≫ p' ≫ c' = p'') (hq' : b' ≫ q' ≫ c' = q'') :
    joinRightMappingChange p q a b c hp hq ≫ joinRightMappingChange p' q' a' b' c' hp' hq' =
      joinRightMappingChange p q (a' ≫ a) (b' ≫ b) (c ≫ c')
        (by simpa only [Category.assoc, reassoc_of% hp] using hp')
        (by simpa only [Category.assoc, reassoc_of% hq] using hq') := by
  let T := joinRightMapping p q
  apply (joinRightMappingHomEquiv p'' q'' T).injective
  apply Subtype.ext
  rw [joinRightMappingChange_probe, ← Category.id_comp (joinRightMappingChange p q a b c hp hq),
    joinRightMappingChange_probe]
  conv_rhs => rw [← Category.id_comp (joinRightMappingChange p q (a' ≫ a) (b' ≫ b) (c ≫ c')
    (p' := p'') (q' := q'')
    (by simpa only [Category.assoc, reassoc_of% hp] using hp')
    (by simpa only [Category.assoc, reassoc_of% hq] using hq')), joinRightMappingChange_probe]
  simp only [← Category.assoc]
  rw [← Functor.map_comp]
  simp only [prod_comp, tensorHom_comp_tensorHom, Category.id_comp]

@[simp]
theorem joinMappingComparisonTargetChange_id :
    joinMappingComparisonTargetChange p q (𝟙 K) (𝟙 L) (𝟙 C)
      (p' := p) (q' := q) (by simp) (by simp) = 𝟙 _ := by
  let T := joinMappingComparisonTarget p q
  apply (joinMappingComparisonTargetHomEquiv p q T).injective
  apply Subtype.ext
  rw [← Category.id_comp (joinMappingComparisonTargetChange p q (𝟙 K) (𝟙 L) (𝟙 C)
    (p' := p) (q' := q) (by simp) (by simp)), joinMappingComparisonTargetChange_probe]
  simp

theorem joinMappingComparisonTargetChange_comp {K'' L'' C'' : SSet.{u}}
    (a' : K'' ⟶ K') (b' : L'' ⟶ L') (c' : C' ⟶ C'')
    {p'' : K'' ⟶ C''} {q'' : L'' ⟶ C''}
    (hp' : a' ≫ p' ≫ c' = p'') (hq' : b' ≫ q' ≫ c' = q'') :
    joinMappingComparisonTargetChange p q a b c hp hq ≫ joinMappingComparisonTargetChange p' q' a' b' c' hp' hq' =
      joinMappingComparisonTargetChange p q (a' ≫ a) (b' ≫ b) (c ≫ c')
        (by simpa only [Category.assoc, reassoc_of% hp] using hp')
        (by simpa only [Category.assoc, reassoc_of% hq] using hq') := by
  let T := joinMappingComparisonTarget p q
  apply (joinMappingComparisonTargetHomEquiv p'' q'' T).injective
  apply Subtype.ext
  rw [joinMappingComparisonTargetChange_probe, ← Category.id_comp (joinMappingComparisonTargetChange p q a b c hp hq),
    joinMappingComparisonTargetChange_probe]
  conv_rhs => rw [← Category.id_comp (joinMappingComparisonTargetChange p q (a' ≫ a) (b' ≫ b) (c ≫ c')
    (p' := p'') (q' := q'')
    (by simpa only [Category.assoc, reassoc_of% hp] using hp')
    (by simpa only [Category.assoc, reassoc_of% hq] using hq')), joinMappingComparisonTargetChange_probe]
  simp only [← Category.assoc]
  simp only [← whiskerLeft_comp, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc]

end Changes

open KanHomotopyCategory

private def kanIsoOfHomotopyInverse {X Y : KanHomotopyCategory.{u}}
    (f : X.obj ⟶ Y.obj) (h : HasSimplicialHomotopyInverse f) : X ≅ Y := by
  letI := (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := X) (Y := Y) f).2 h
  exact asIso (classOf f)

private theorem zigzag_naturality {D : Type*} [Category D]
    {X Y Z X' Y' Z' : D} (f : X ≅ Z) (g : Y ≅ Z) (f' : X' ≅ Z') (g' : Y' ≅ Z')
    {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'}
    (hl : x ≫ f'.hom = f.hom ≫ z) (hr : y ≫ g'.hom = g.hom ≫ z) :
    x ≫ (f' ≪≫ g'.symm).hom = (f ≪≫ g.symm).hom ≫ y := by
  apply (cancel_mono g'.hom).1
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, hr, Iso.inv_hom_id_assoc] using hl

/-- The left-parameter join mapping space as an object of the Kan homotopy category. -/
abbrev kanJoinLeftMapping [C.Quasicategory] : KanHomotopyCategory.{u} :=
  ⟨joinLeftMapping p q, kanComplex_joinLeftMapping p q⟩

/-- The right-parameter join mapping space as an object of the Kan homotopy category. -/
abbrev kanJoinRightMapping [C.Quasicategory] : KanHomotopyCategory.{u} :=
  ⟨joinRightMapping p q, kanComplex_joinRightMapping p q⟩

private abbrev kanJoinMappingTarget [C.Quasicategory] : KanHomotopyCategory.{u} :=
  ⟨joinMappingComparisonTarget p q, kanComplex_joinMappingComparisonTarget p q⟩

private def joinLeftIso [C.Quasicategory] : kanJoinLeftMapping p q ≅ kanJoinMappingTarget p q :=
  kanIsoOfHomotopyInverse _ (hasSimplicialHomotopyInverse_joinLeftMappingComparison p q)

private def joinRightIso [C.Quasicategory] : kanJoinRightMapping p q ≅ kanJoinMappingTarget p q :=
  kanIsoOfHomotopyInverse _ (hasSimplicialHomotopyInverse_joinRightMappingToCommon p q)

/-- The two original join mapping spaces are canonically isomorphic in the Kan homotopy
category, via the two comparisons with the common cylinder object. -/
def joinMappingHomotopyIso [C.Quasicategory] : kanJoinLeftMapping p q ≅ kanJoinRightMapping p q :=
  joinLeftIso p q ≪≫ (joinRightIso p q).symm

/-- The comparison intertwines the actual simultaneous restrictions and target postcomposition. -/
theorem joinMappingHomotopyIso_naturality [C.Quasicategory] [C'.Quasicategory]
    (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C') {p' : K' ⟶ C'} {q' : L' ⟶ C'}
    (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q') :
    classOf (X := kanJoinLeftMapping p q) (Y := kanJoinLeftMapping p' q')
        (joinLeftMappingChange p q a b c hp hq) ≫ (joinMappingHomotopyIso p' q').hom =
      (joinMappingHomotopyIso p q).hom ≫
        classOf (X := kanJoinRightMapping p q) (Y := kanJoinRightMapping p' q')
          (joinRightMappingChange p q a b c hp hq) := by
  let z := classOf (X := kanJoinMappingTarget p q) (Y := kanJoinMappingTarget p' q')
    (joinMappingComparisonTargetChange p q a b c hp hq)
  refine zigzag_naturality (joinLeftIso p q) (joinRightIso p q)
    (joinLeftIso p' q') (joinRightIso p' q') (z := z) ?_ ?_
  · change _ ≫ classOf (X := kanJoinLeftMapping p' q') (Y := kanJoinMappingTarget p' q')
      (joinLeftMappingComparison p' q') =
      classOf (X := kanJoinLeftMapping p q) (Y := kanJoinMappingTarget p q)
        (joinLeftMappingComparison p q) ≫ z
    dsimp only [z]
    rw [← classOf_comp, ← classOf_comp, (joinMappingComparison_change p q a b c hp hq).1]
  · change _ ≫ classOf (X := kanJoinRightMapping p' q') (Y := kanJoinMappingTarget p' q')
      (joinRightMappingToCommon p' q') =
      classOf (X := kanJoinRightMapping p q) (Y := kanJoinMappingTarget p q)
        (joinRightMappingToCommon p q) ≫ z
    dsimp only [z]
    rw [← classOf_comp, ← classOf_comp, (joinMappingComparison_change p q a b c hp hq).2]

section Vertex

variable [C.Quasicategory] (y : C _⦋0⦌)

/-- The strict fiber of the original undercategory over a vertex, as a Kan homotopy type. -/
abbrev kanUndercategoryFiber : KanHomotopyCategory.{u} :=
  ⟨simplicialUndercategoryFiber p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C), kanComplex_simplicialUndercategoryFiber _ _⟩

private abbrev kanFatPointSections : KanHomotopyCategory.{u} :=
  ⟨sectionSpace (fatOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) p,
    sectionSpace_kanComplex_of_rightFibration _
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_fatOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))) p⟩

/-- Sections of the original representable right fibration, as a Kan homotopy type. -/
abbrev kanPointSections : KanHomotopyCategory.{u} :=
  ⟨sectionSpace (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) p,
    sectionSpace_kanComplex_of_rightFibration _
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))) p⟩

private abbrev pointOverComparison :
    Over.mk (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) ⟶
      Over.mk (fatOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) :=
  Over.homMk (fatOvercategoryComparison (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) (fatOvercategoryComparison_projection _)

private def fiberIsoFatSections : kanUndercategoryFiber p y ≅ kanFatPointSections p y :=
  kanIsoOfHomotopyInverse _ (coneFiberToFatPointSections_inverse p y)

private def pointSectionsIsoFat : kanPointSections p y ≅ kanFatPointSections p y :=
  kanIsoOfHomotopyInverse _ ((pointOvercategoryComparison_sectionEquivalence y (Over.mk p)).2.2)

/-- The strict fiber and the space of sections of the thin representable right fibration
in the proof of HTT 4.1.1.7, compared in the Kan homotopy category. -/
def undercategoryFiberPointSectionsIso : kanUndercategoryFiber p y ≅ kanPointSections p y :=
  fiberIsoFatSections p y ≪≫ (pointSectionsIsoFat p y).symm

/-- The isomorphism in the proof of HTT 4.1.1.7 intertwines the actual restrictions
on the strict fiber and on the original section space, along any map of shapes. -/
theorem undercategoryFiberPointSectionsIso_restriction (i : K' ⟶ K) :
    classOf (X := kanUndercategoryFiber p y) (Y := kanUndercategoryFiber (i ≫ p) y)
        (simplicialUndercategoryFiberRestrict p i (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) ≫
      (undercategoryFiberPointSectionsIso (i ≫ p) y).hom =
    (undercategoryFiberPointSectionsIso p y).hom ≫
      classOf (X := kanPointSections p y) (Y := kanPointSections (i ≫ p) y)
        (sectionSpaceRestriction i (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) p) := by
  let z := classOf (X := kanFatPointSections p y) (Y := kanFatPointSections (i ≫ p) y)
    (sectionSpaceRestriction i (fatOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) p)
  refine zigzag_naturality (fiberIsoFatSections p y) (pointSectionsIsoFat p y)
    (fiberIsoFatSections (i ≫ p) y) (pointSectionsIsoFat (i ≫ p) y) (z := z) ?_ ?_
  · change _ ≫ classOf (X := kanUndercategoryFiber (i ≫ p) y) (Y := kanFatPointSections (i ≫ p) y)
        (coneFiberToFatPointSections (i ≫ p) y) =
      classOf (X := kanUndercategoryFiber p y) (Y := kanFatPointSections p y)
        (coneFiberToFatPointSections p y) ≫ z
    dsimp only [z]
    rw [← classOf_comp, ← classOf_comp, coneFiberToFatPointSections_restriction]
  · let f := pointOverComparison y
    change _ ≫ classOf (X := kanPointSections (i ≫ p) y) (Y := kanFatPointSections (i ≫ p) y)
        (sectionSpacePostcompose _ _ f.left f.w (i ≫ p)) =
      classOf (X := kanPointSections p y) (Y := kanFatPointSections p y)
        (sectionSpacePostcompose _ _ f.left f.w p) ≫ z
    dsimp only [z]
    rw [← classOf_comp, ← classOf_comp]
    exact congrArg (classOf (X := kanPointSections p y)
      (Y := kanFatPointSections (i ≫ p) y)) (sectionSpaceRestriction_postcompose f p i)

/-- The source proof of HTT Proposition 4.1.1.7 via restriction of sections of the
representable right fibration. -/
theorem IsCofinal.hasSimplicialHomotopyInverse_fiberRestrict_via_sections (i : K' ⟶ K)
    (hi : IsCofinal i) :
    HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberRestrict p i (SSet.const y)) := by
  let q := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  have hq : rightFibrations q := (isRightFibration_iff_rightFibrations q).1
    (isRightFibration_simplicialOvercategoryProjection _)
  have h := ((isCofinal_iff_isRightCofinal i).1 hi).hasSimplicialHomotopyInverse_restriction hq p
  let : IsIso (classOf (X := kanPointSections p y) (Y := kanPointSections (i ≫ p) y)
    (sectionSpaceRestriction i q p)) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 h
  apply (isIso_classOf_iff_hasSimplicialHomotopyInverse
    (X := kanUndercategoryFiber p y) (Y := kanUndercategoryFiber (i ≫ p) y) _).1
  rw [← isIso_comp_right_iff _ (undercategoryFiberPointSectionsIso (i ≫ p) y).hom,
    undercategoryFiberPointSectionsIso_restriction]
  infer_instance

end Vertex

end

end HigherToposTheory
