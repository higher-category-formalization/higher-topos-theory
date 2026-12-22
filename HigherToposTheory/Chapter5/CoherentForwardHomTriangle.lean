module

public import HigherToposTheory.Chapter5.CoherentNervePostcomposition
public import LeanFormalizations.Quasicategories.SimplicialWalkingArrow
import all HigherToposTheory.Chapter5.EnrichedNerveAdjunction

/-!
# Forward Homs on three specified objects

The forward Homs of three objects form a simplicial category with identity
endomorphisms and empty backward Homs. This permits the use of Kan forward
Homs for a composition calculation in an ambient simplicial category.
-/

public section

open CategoryTheory EnrichedCategory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

universe u

namespace ForwardHomTriangle

/-- The three positions are distinct even if some of the specified objects agree. -/
inductive Position : Type u where
  | start
  | center
  | finish

variable {A : SmallSimplicialCategory.{u}}

private abbrev empty : SSet.{u} := (⊥ : (𝟙_ SSet.{u}).Subcomplex)

private theorem empty_elim {d : SimplexCategoryᵒᵖ} (x : empty.{u}.obj d) : False :=
  x.property

/-- Keep the three forward Homs, retaining each original composition. -/
@[expose] def hom (x y z : A) (a b : Position.{u}) : SSet.{u} :=
  match a, b with
  | .start, .center => x ⟶[SSet.{u}] y
  | .start, .finish => x ⟶[SSet.{u}] z
  | .center, .finish => y ⟶[SSet.{u}] z
  | .start, .start => 𝟙_ SSet.{u}
  | .center, .center => 𝟙_ SSet.{u}
  | .finish, .finish => 𝟙_ SSet.{u}
  | _, _ => (⊥ : (𝟙_ SSet.{u}).Subcomplex)

variable (x y z : A)

private abbrev comp (a b c : Position.{u}) :
    hom x y z a b ⊗ hom x y z b c ⟶ hom x y z a c :=
  match a, b, c with
  | .start, .start, _ => snd _ _
  | .center, .center, _ => snd _ _
  | .finish, .finish, _ => snd _ _
  | _, .start, .start => fst _ _
  | _, .center, .center => fst _ _
  | _, .finish, .finish => fst _ _
  | .start, .center, .finish => eComp SSet.{u} x y z
  | .center, .start, _ => fst _ _ ≫ Subcomplex.isInitialBot.to _
  | .finish, .start, _ => fst _ _ ≫ Subcomplex.isInitialBot.to _
  | .finish, .center, _ => fst _ _ ≫ Subcomplex.isInitialBot.to _
  | _, .center, .start => snd _ _ ≫ Subcomplex.isInitialBot.to _
  | _, .finish, .start => snd _ _ ≫ Subcomplex.isInitialBot.to _
  | _, .finish, .center => snd _ _ ≫ Subcomplex.isInitialBot.to _

@[instance_reducible] private def enrichment : EnrichedCategory SSet.{u} Position.{u} where
  Hom := hom x y z
  id
    | .start => 𝟙 _
    | .center => 𝟙 _
    | .finish => 𝟙 _
  comp := comp x y z
  id_comp a b := by
    cases a <;> cases b
    all_goals
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro f
      rfl
  comp_id a b := by
    cases a <;> cases b
    all_goals
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro f
      rfl
  assoc a b c d := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨f, g, h⟩
    cases a <;> cases b <;> cases c <;> cases d
    all_goals first
      | exact False.elim (empty_elim f)
      | exact False.elim (empty_elim g)
      | exact False.elim (empty_elim h)
      | rfl

/-- The simplicial category of the three positions and their forward Homs. -/
def category : SmallSimplicialCategory.{u} := ⟨Position.{u}, enrichment x y z⟩

/-- The vertex specified by its position in the forward triangle. -/
def vertex (a : Position.{u}) : (simplicialNerveFunctor.obj (category x y z)) _⦋0⦌ :=
  (coherentNerveVertexEquiv (category x y z)).symm a

private def object (a : Position.{u}) : A := match a with
  | .start => x
  | .center => y
  | .finish => z

private def map (a b : Position.{u}) :
    hom x y z a b ⟶ (object x y z a ⟶[SSet.{u}] object x y z b) := by
  cases a <;> cases b
  all_goals first
    | exact eId SSet.{u} _
    | exact 𝟙 _
    | exact Subcomplex.isInitialBot.to _

private theorem comp_unit_left (a b : A) :
    (eId SSet.{u} a ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} a a b = snd _ _ := by
  apply (cancel_epi (λ_ (a ⟶[SSet.{u}] b)).inv).1
  rw [tensorHom_id, e_id_comp]
  exact ((λ_ (a ⟶[SSet.{u}] b)).inv_hom_id).symm

private theorem comp_unit_right (a b : A) :
    (𝟙 _ ⊗ₘ eId SSet.{u} b) ≫ eComp SSet.{u} a b b = fst _ _ := by
  apply (cancel_epi (ρ_ (a ⟶[SSet.{u}] b)).inv).1
  rw [id_tensorHom, e_comp_id]
  exact ((ρ_ (a ⟶[SSet.{u}] b)).inv_hom_id).symm

private theorem comp_unit_both (a : A) :
    (eId SSet.{u} a ⊗ₘ eId SSet.{u} a) ≫ eComp SSet.{u} a a a =
      snd _ _ ≫ eId SSet.{u} a := by
  have he : (𝟙 (𝟙_ SSet.{u}) ⊗ₘ eId SSet.{u} a) ≫ (eId SSet.{u} a ⊗ₘ 𝟙 _) =
      eId SSet.{u} a ⊗ₘ eId SSet.{u} a := by
    rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [← he, Category.assoc, comp_unit_left, tensorHom_snd]

set_option backward.isDefEq.respectTransparency false in
/-- Send each position to its specified object and each forward Hom by the identity. -/
def inclusion : category x y z ⟶ A where
  obj := object x y z
  map := map x y z
  map_id a := by
    cases a <;> exact Category.id_comp _
  map_comp a b c := by
    cases a <;> cases b <;> cases c
    all_goals first
      | rfl
      | exact (comp_unit_both _).symm
      | exact (Category.comp_id _).trans (comp_unit_left _ _).symm
      | exact (Category.comp_id _).trans (comp_unit_right _ _).symm
      | apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        rintro ⟨f, g⟩
        first
        | exact False.elim (empty_elim f)
        | exact False.elim (empty_elim g)

@[simp]
theorem inclusion_vertex_start :
    (simplicialNerveFunctor.map (inclusion x y z)).app (op ⦋0⦌) (vertex x y z .start) =
      (coherentNerveVertexEquiv A).symm x := by
  apply (coherentNerveVertexEquiv A).injective
  rw [coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply]
  exact congrArg (inclusion x y z).obj ((coherentNerveVertexEquiv _).apply_symm_apply _)

@[simp]
theorem inclusion_vertex_center :
    (simplicialNerveFunctor.map (inclusion x y z)).app (op ⦋0⦌) (vertex x y z .center) =
      (coherentNerveVertexEquiv A).symm y := by
  apply (coherentNerveVertexEquiv A).injective
  rw [coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply]
  exact congrArg (inclusion x y z).obj ((coherentNerveVertexEquiv _).apply_symm_apply _)

@[simp]
theorem inclusion_vertex_finish :
    (simplicialNerveFunctor.map (inclusion x y z)).app (op ⦋0⦌) (vertex x y z .finish) =
      (coherentNerveVertexEquiv A).symm z := by
  apply (coherentNerveVertexEquiv A).injective
  rw [coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply]
  exact congrArg (inclusion x y z).obj ((coherentNerveVertexEquiv _).apply_symm_apply _)

set_option backward.isDefEq.respectTransparency false in
/-- Kan conditions are needed only for the three strict forward pairs. -/
theorem nerve_quasicategory (hxy : (x ⟶[SSet.{u}] y).KanComplex)
    (hxz : (x ⟶[SSet.{u}] z).KanComplex) (hyz : (y ⟶[SSet.{u}] z).KanComplex) :
    (simplicialNerveFunctor.obj (category x y z)).Quasicategory := by
  apply nerve_quasicategory_of_locallyKan
  intro a b
  cases a <;> cases b
  all_goals first
    | exact hxy
    | exact hxz
    | exact hyz
    | exact empty_kanComplex
    | change (𝟙_ SSet.{u}).KanComplex
      exact (kanComplex_iff_hornFilling _).2
        (fun _ _ _ ↦ ⟨toUnit _, (isTerminalTensorUnit).hom_ext _ _⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_forwardHomMap {a b : Position.{u}}
    (h : IsIso ((inclusion x y z).map a b)) :
    IsIso (homMap (inclusion x y z)
      (coherentNerveVertexEquiv_naturality (inclusion x y z) (vertex x y z a)).symm
      (coherentNerveVertexEquiv_naturality (inclusion x y z) (vertex x y z b)).symm) := by
  unfold homMap
  have : IsIso ((inclusion x y z).map
      (coherentNerveVertexEquiv _ (vertex x y z a)) (coherentNerveVertexEquiv _ (vertex x y z b))) := by
    unfold vertex
    rw [(coherentNerveVertexEquiv (category x y z)).apply_symm_apply a,
      (coherentNerveVertexEquiv (category x y z)).apply_symm_apply b]
    exact h
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The postcomposition square for three actual ambient objects requires
only the Kan conditions on their forward Homs. -/
theorem evaluatedPostcompose {T : SSet.{u}} [T.Quasicategory]
    (f : simplicialNerveFunctor.obj A ⟶ T)
    {a b c : (simplicialNerveFunctor.obj A) _⦋0⦌} (e : Edge b c)
    (hab : (coherentNerveVertexEquiv A a ⟶[SSet.{u}] coherentNerveVertexEquiv A b).KanComplex)
    (hac : (coherentNerveVertexEquiv A a ⟶[SSet.{u}] coherentNerveVertexEquiv A c).KanComplex)
    (hbc : (coherentNerveVertexEquiv A b ⟶[SSet.{u}] coherentNerveVertexEquiv A c).KanComplex)
    (h : IsIso (coherentNerveRightMappingToHom a b))
    (h' : IsIso (coherentNerveRightMappingToHom a c)) :
    evaluatedEnrichedHom f a b h ≫
      toSimplicialGeometricHomotopyCategory.map (rightMappingSpacePostcompose (f.app _ a) (e.map f)) =
    toSimplicialGeometricHomotopyCategory.map
      (enrichedHomPostcompose (coherentNerveVertexEquiv A a) (coherentNerveEdgePoint e)) ≫
      evaluatedEnrichedHom f a c h' := by
  let x := coherentNerveVertexEquiv A a
  let y := coherentNerveVertexEquiv A b
  let z := coherentNerveVertexEquiv A c
  let F := inclusion x y z
  let a₀ := vertex x y z .start
  let b₀ := vertex x y z .center
  let c₀ := vertex x y z .finish
  have ha : (simplicialNerveFunctor.map F).app (op ⦋0⦌) a₀ = a :=
    (inclusion_vertex_start x y z).trans ((coherentNerveVertexEquiv A).symm_apply_apply a)
  have hb : (simplicialNerveFunctor.map F).app (op ⦋0⦌) b₀ = b :=
    (inclusion_vertex_center x y z).trans ((coherentNerveVertexEquiv A).symm_apply_apply b)
  have hc : (simplicialNerveFunctor.map F).app (op ⦋0⦌) c₀ = c :=
    (inclusion_vertex_finish x y z).trans ((coherentNerveVertexEquiv A).symm_apply_apply c)
  let : (simplicialNerveFunctor.obj (category x y z)).Quasicategory := nerve_quasicategory x y z hab hac hbc
  let : (coherentNerveVertexEquiv _ a₀ ⟶[SSet.{u}] coherentNerveVertexEquiv _ b₀).KanComplex := by
    simp only [a₀, b₀, vertex, Equiv.apply_symm_apply]
    change (x ⟶[SSet.{u}] y).KanComplex
    exact hab
  let : (coherentNerveVertexEquiv _ a₀ ⟶[SSet.{u}] coherentNerveVertexEquiv _ c₀).KanComplex := by
    simp only [a₀, c₀, vertex, Equiv.apply_symm_apply]
    change (x ⟶[SSet.{u}] z).KanComplex
    exact hac
  let m := homMap F (coherentNerveVertexEquiv_naturality F b₀).symm
    (coherentNerveVertexEquiv_naturality F c₀).symm
  let : IsIso m := isIso_forwardHomMap x y z (a := .center) (b := .finish)
    (by change IsIso (𝟙 (y ⟶[SSet.{u}] z)); infer_instance)
  have hm := isIso_forwardHomMap x y z (a := .start) (b := .center)
    (by change IsIso (𝟙 (x ⟶[SSet.{u}] y)); infer_instance)
  let a₁ := (simplicialNerveFunctor.map F).app (op ⦋0⦌) a₀
  let b₁ := (simplicialNerveFunctor.map F).app (op ⦋0⦌) b₀
  let c₁ := (simplicialNerveFunctor.map F).app (op ⦋0⦌) c₀
  suffices comparison : ∀ (edge : Edge b₁ c₁)
      (hab' : IsIso (coherentNerveRightMappingToHom a₁ b₁))
      (hac' : IsIso (coherentNerveRightMappingToHom a₁ c₁)),
      evaluatedEnrichedHom f a₁ b₁ hab' ≫
        toSimplicialGeometricHomotopyCategory.map
          (rightMappingSpacePostcompose (f.app _ a₁) (edge.map f)) =
      toSimplicialGeometricHomotopyCategory.map
        (enrichedHomPostcompose (coherentNerveVertexEquiv A a₁) (coherentNerveEdgePoint edge)) ≫
        evaluatedEnrichedHom f a₁ c₁ hac' by
    change a₁ = a at ha
    change b₁ = b at hb
    change c₁ = c at hc
    rw [ha, hb, hc] at comparison
    exact comparison e h h'
  intro edge hab' hac'
  let p := coherentNerveEdgePoint edge ≫ inv m
  let e₀ := coherentNerveSimplicialEdgeOfPoint p
  have he : e₀.map (simplicialNerveFunctor.map F) = edge := by
    apply coherentNerveEdgePoint_injective
    rw [coherentNerveEdgePoint_naturality, coherentNerveEdgePoint_ofPoint]
    change (coherentNerveEdgePoint edge ≫ inv m) ≫ m = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [← he]
  exact evaluatedEnrichedHom_postcompose_of_restriction f F a₀ e₀
    (isIso_coherentNerveRightMappingToHom _ _) (isIso_coherentNerveRightMappingToHom _ _) hab' hac' hm

end ForwardHomTriangle

end

end HigherToposTheory
