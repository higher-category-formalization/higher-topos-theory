module

public import HigherToposTheory.Chapter5.CartesianParametrizedOvercategories
import all HigherToposTheory.Chapter5.CartesianParametrizedOvercategories
import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Base change of parametrized fat overcategories

For a diagram parametrized over a base, pulling back its fat overcategory
restricts the diagram itself. The comparison keeps the free cone vertex
and its cylinder and commutes with successive changes of base. This
applies to the three actual faces in the proof of HTT Lemma 5.2.5.2.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.ParametrizedFatOvercategory

noncomputable section

private abbrev paths (K : SSet.{u}) : SSet.{u} ⥤ SSet.{u} :=
  (ihom K) ⋙ ihom I

private abbrev ends (K : SSet.{u}) : SSet.{u} ⥤ SSet.{u} :=
  (ihom K) ⋙ ihom B

private theorem endValues_changeBase {K X X' S T : SSet.{u}}
    {r : X ⟶ S} {r' : X' ⟶ T} {g : T ⟶ S} {u : X' ⟶ X}
    {p : K ⊗ S ⟶ X} {p' : K ⊗ T ⟶ X'}
    (w : u ≫ r = r' ≫ g) (hp : p' ≫ u = (K ◁ g) ≫ p) :
    endValues r' p' ≫ (ends K).map u = u ≫ endValues r p := by
  apply boundaryExp_hom_ext
  · simp only [ends, Functor.comp_map, Category.assoc, ihom_map_comp_evalAtVertex, endValues,
      eval_boundaryPair₀, reassoc_of% eval_boundaryPair₀, constExp_natural]
  · simp only [ends, Functor.comp_map, Category.assoc, ihom_map_comp_evalAtVertex, endValues,
      eval_boundaryPair₁, reassoc_of% eval_boundaryPair₁]
    rw [← curry_natural_right, hp, curry_natural_left, reassoc_of% w]

private theorem endValues_toBase {K X T : SSet.{u}} {r : X ⟶ T}
    {p : K ⊗ T ⟶ X} (hp : p ≫ r = snd K T) :
    endValues r p ≫ (ends K).map r =
      r ≫ boundaryPair (constExp K T) (constExp K T) := by
  apply boundaryExp_hom_ext
  · simp only [ends, Functor.comp_map, Category.assoc, ihom_map_comp_evalAtVertex, endValues,
      eval_boundaryPair₀, reassoc_of% eval_boundaryPair₀, constExp_natural]
  · simp only [ends, Functor.comp_map, Category.assoc, ihom_map_comp_evalAtVertex, endValues,
      eval_boundaryPair₁, reassoc_of% eval_boundaryPair₁, constExp]
    rw [← curry_natural_right, hp]

private theorem baseValues_restrict {K X T : SSet.{u}} (r : X ⟶ T) :
    baseValues (K := K) r ≫ (pre j).app (exp K T) =
      r ≫ boundaryPair (constExp K T) (constExp K T) := by
  apply boundaryExp_hom_ext
  · simp only [Category.assoc, baseValues, pre_eval, constExp_eval,
      Category.comp_id, eval_boundaryPair₀]
  · simp only [Category.assoc, baseValues, pre_eval, constExp_eval,
      Category.comp_id, eval_boundaryPair₁]

private theorem baseValues_changeBase {K X X' S T : SSet.{u}}
    {r : X ⟶ S} {r' : X' ⟶ T} {g : T ⟶ S} {u : X' ⟶ X}
    (w : u ≫ r = r' ≫ g) :
    baseValues (K := K) r' ≫ (paths K).map g = u ≫ baseValues (K := K) r := by
  simp only [baseValues, paths, Functor.comp_map, Category.assoc, constExp_natural, reassoc_of% constExp_natural]
  rw [reassoc_of% w]

private theorem restrict_naturality {K X Y : SSet.{u}} (f : X ⟶ Y) :
    (pre j).app (exp K X) ≫ (ends K).map f =
      (paths K).map f ≫ (pre j).app (exp K Y) :=
  ((pre j).naturality ((ihom K).map f)).symm

/-- Restriction of a parametrized fat overcategory along a compatible change of base. -/
def changeBaseMap {K X X' S T : SSet.{u}}
    {r : X ⟶ S} {r' : X' ⟶ T} {g : T ⟶ S} {u : X' ⟶ X}
    {p : K ⊗ S ⟶ X} {p' : K ⊗ T ⟶ X'}
    (w : u ≫ r = r' ≫ g) (hp : p' ≫ u = (K ◁ g) ≫ p) :
    obj r' p' ⟶ obj r p :=
  assemble (projection r' p' ≫ u) (path r' p' ≫ (paths K).map u)
    (by
      rw [Category.assoc, ← restrict_naturality u, ← Category.assoc, path_res,
        Category.assoc, endValues_changeBase w hp, Category.assoc])
    (by
      change (path r' p' ≫ (paths K).map u) ≫ (paths K).map r = _
      rw [Category.assoc, ← Functor.map_comp, w, Functor.map_comp,
        ← Category.assoc]
      change (path r' p' ≫ (ihom I).map ((ihom K).map r')) ≫ (paths K).map g = _
      rw [path_base, Category.assoc, baseValues_changeBase w, Category.assoc])

@[reassoc (attr := simp)]
theorem changeBaseMap_projection {K X X' S T : SSet.{u}}
    {r : X ⟶ S} {r' : X' ⟶ T} {g : T ⟶ S} {u : X' ⟶ X}
    {p : K ⊗ S ⟶ X} {p' : K ⊗ T ⟶ X'}
    (w : u ≫ r = r' ≫ g) (hp : p' ≫ u = (K ◁ g) ≫ p) :
    changeBaseMap (p := p) w hp ≫ projection r p = projection r' p' ≫ u :=
  assemble_projection ..

@[reassoc]
private theorem changeBaseMap_path {K X X' S T : SSet.{u}}
    {r : X ⟶ S} {r' : X' ⟶ T} {g : T ⟶ S} {u : X' ⟶ X}
    {p : K ⊗ S ⟶ X} {p' : K ⊗ T ⟶ X'}
    (w : u ≫ r = r' ≫ g) (hp : p' ≫ u = (K ◁ g) ≫ p) :
    changeBaseMap (p := p) w hp ≫ path r p = path r' p' ≫ (paths K).map u :=
  assemble_path ..

/-- In a change of base, the canonical map of fat overcategories and the
free-vertex projections form a pullback square. -/
theorem isPullback_changeBaseMap {K X X' S T : SSet.{u}}
    {r : X ⟶ S} {r' : X' ⟶ T} {g : T ⟶ S} {u : X' ⟶ X}
    {p : K ⊗ S ⟶ X} {p' : K ⊗ T ⟶ X'}
    (pb : IsPullback u r' r g) (hp : p' ≫ u = (K ◁ g) ≫ p)
    (hp' : p' ≫ r' = snd K T) :
    IsPullback (changeBaseMap pb.w hp) (projection r' p') (projection r p) u := by
  let H := paths K
  let E := ends K
  let hpb := pb.map H
  let epb := pb.map E
  let f := changeBaseMap pb.w hp
  have existsLift (s : PullbackCone (projection r p) u) :
      ∃ l : s.pt ⟶ obj r' p', l ≫ f = s.fst ∧ l ≫ projection r' p' = s.snd := by
    have hbase : (s.fst ≫ path r p) ≫ H.map r =
        (s.snd ≫ baseValues (K := K) r') ≫ H.map g := by
      change (s.fst ≫ path r p) ≫ (ihom I).map ((ihom K).map r) = _
      rw [Category.assoc, path_base, ← Category.assoc, s.condition,
        Category.assoc, Category.assoc, baseValues_changeBase pb.w]
    let h := hpb.lift (s.fst ≫ path r p) (s.snd ≫ baseValues (K := K) r') hbase
    have hfirst : h ≫ H.map u = s.fst ≫ path r p := IsPullback.lift_fst ..
    have hsecond : h ≫ H.map r' = s.snd ≫ baseValues (K := K) r' := IsPullback.lift_snd ..
    have hend : h ≫ (pre j).app (exp K X') = s.snd ≫ endValues r' p' := by
      apply epb.hom_ext
      · change (_ ≫ _) ≫ E.map u = (_ ≫ _) ≫ E.map u
        rw [Category.assoc, restrict_naturality u, ← Category.assoc, hfirst,
          Category.assoc, path_res, Category.assoc, endValues_changeBase pb.w hp,
          ← Category.assoc s.snd u, ← s.condition, Category.assoc]
      · change (_ ≫ _) ≫ E.map r' = (_ ≫ _) ≫ E.map r'
        rw [Category.assoc, restrict_naturality r', ← Category.assoc, hsecond,
          Category.assoc, baseValues_restrict, Category.assoc, endValues_toBase hp']
    let l := assemble (r := r') (p := p') s.snd h hend hsecond
    refine ⟨l, ?_, assemble_projection ..⟩
    apply obj_hom_ext
    · change (l ≫ changeBaseMap pb.w hp) ≫ projection r p = _
      rw [Category.assoc, changeBaseMap_projection, assemble_projection_assoc, s.condition]
    · change (l ≫ changeBaseMap pb.w hp) ≫ path r p = _
      rw [Category.assoc, changeBaseMap_path, assemble_path_assoc, hfirst]
  refine ⟨⟨changeBaseMap_projection pb.w hp⟩, ⟨?_⟩⟩
  refine PullbackCone.IsLimit.mk (changeBaseMap_projection pb.w hp)
    (fun s ↦ (existsLift s).choose) (fun s ↦ (existsLift s).choose_spec.1)
    (fun s ↦ (existsLift s).choose_spec.2) ?_
  intro s m hm hn
  apply obj_hom_ext (hn.trans (existsLift s).choose_spec.2.symm)
  apply hpb.hom_ext
  · change (m ≫ path r' p') ≫ H.map u =
      ((existsLift s).choose ≫ path r' p') ≫ H.map u
    rw [Category.assoc, Category.assoc, ← changeBaseMap_path pb.w hp,
      ← Category.assoc, ← Category.assoc, hm, (existsLift s).choose_spec.1]
  · change (m ≫ path r' p') ≫ (ihom I).map ((ihom K).map r') =
      ((existsLift s).choose ≫ path r' p') ≫ (ihom I).map ((ihom K).map r')
    rw [Category.assoc, Category.assoc, path_base, ← Category.assoc,
      ← Category.assoc, hn, (existsLift s).choose_spec.2]


/-- Both base-change maps agree with the canonical map for their composite. -/
theorem changeBaseMap_comp {K X X' X'' S T U : SSet.{u}}
    {r : X ⟶ S} {r' : X' ⟶ T} {r'' : X'' ⟶ U} {g : T ⟶ S}
    {g' : U ⟶ T} {i : X' ⟶ X} {i' : X'' ⟶ X'}
    {p : K ⊗ S ⟶ X} {p' : K ⊗ T ⟶ X'} {p'' : K ⊗ U ⟶ X''}
    (w : i ≫ r = r' ≫ g) (w' : i' ≫ r' = r'' ≫ g')
    (hp : p' ≫ i = (K ◁ g) ≫ p) (hp' : p'' ≫ i' = (K ◁ g') ≫ p') :
    changeBaseMap w' hp' ≫ changeBaseMap w hp =
      changeBaseMap (p' := p'') (u := i' ≫ i) (g := g' ≫ g)
        (by rw [Category.assoc, w, ← Category.assoc, w', Category.assoc])
        (by rw [← Category.assoc p'', hp', Category.assoc, hp, ← Category.assoc,
          ← whiskerLeft_comp]) := by
  apply obj_hom_ext
  · simp only [Category.assoc, changeBaseMap_projection, changeBaseMap_projection_assoc]
  · simp only [Category.assoc, changeBaseMap_path, changeBaseMap_path_assoc,
      Functor.map_comp]
    rfl

/-- The identity square induces the identity map of relative fat overcategories. -/
theorem changeBaseMap_id {K X S : SSet.{u}} (r : X ⟶ S) (p : K ⊗ S ⟶ X) :
    changeBaseMap (u := 𝟙 X) (g := 𝟙 S) (r := r) (r' := r) (p := p) (p' := p)
      (by simp) (by simp) = 𝟙 _ := by
  apply obj_hom_ext
  · simp only [changeBaseMap_projection, Category.comp_id, Category.id_comp]
  · rw [changeBaseMap_path, (paths K).map_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The relative fat overcategory commutes with the given base pullback,
using the literal projections of the old and new diagram slices. -/
theorem isPullback_changeBaseMap_over {K X X' S T : SSet.{u}}
    {r : X ⟶ S} {r' : X' ⟶ T} {g : T ⟶ S} {u : X' ⟶ X}
    {p : K ⊗ S ⟶ X} {p' : K ⊗ T ⟶ X'}
    (pb : IsPullback u r' r g) (hp : p' ≫ u = (K ◁ g) ≫ p)
    (hp' : p' ≫ r' = snd K T) :
    IsPullback (changeBaseMap pb.w hp) (projection r' p' ≫ r')
      (projection r p ≫ r) g :=
  (isPullback_changeBaseMap pb hp hp').paste_vert pb

section
variable {K X S T : SSet.{u}} (r : X ⟶ S) (p : K ⊗ S ⟶ X)
  (hp : p ≫ r = snd K S) (g : T ⟶ S)

/-- The given product diagram, restricted to the base pullback. -/
def baseChangeParameter : K ⊗ T ⟶ pullback r g :=
  pullback.lift ((K ◁ g) ≫ p) (snd K T)
    (by rw [Category.assoc, hp, whiskerLeft_snd])

@[reassoc (attr := simp)]
theorem baseChangeParameter_fst :
    baseChangeParameter r p hp g ≫ pullback.fst r g = (K ◁ g) ≫ p :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
theorem baseChangeParameter_snd :
    baseChangeParameter r p hp g ≫ pullback.snd r g = snd K T :=
  pullback.lift_snd ..

private abbrev changeParameterMap :
    obj (pullback.snd r g) (baseChangeParameter r p hp g) ⟶ obj r p :=
  changeBaseMap pullback.condition (baseChangeParameter_fst r p hp g)

private theorem changeParameter_isPullback :
    IsPullback (changeParameterMap r p hp g)
      (projection (pullback.snd r g) (baseChangeParameter r p hp g) ≫ pullback.snd r g)
      (projection r p ≫ r) g :=
  isPullback_changeBaseMap_over (IsPullback.of_hasPullback r g)
    (baseChangeParameter_fst r p hp g) (baseChangeParameter_snd r p hp g)

/-- Pulling back the actual fat overcategory over `S` identifies it with the
actual fat overcategory of the restricted product diagram over `T`. -/
def baseChangeIso :
    (Over.pullback g).obj (overObj r p) ≅
      overObj (pullback.snd r g) (baseChangeParameter r p hp g) := by
  let e := (changeParameter_isPullback r p hp g).isoPullback
  exact Over.isoMk e.symm (by
    change e.inv ≫ _ = pullback.snd (projection r p ≫ r) g
    rw [e.inv_comp_eq]
    exact (changeParameter_isPullback r p hp g).isoPullback_hom_snd.symm)

@[reassoc (attr := simp)]
theorem baseChangeIso_projection :
    (baseChangeIso r p hp g).hom ≫ projectionOver _ (baseChangeParameter r p hp g) =
      (Over.pullback g).map (projectionOver r p) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · let e := (changeParameter_isPullback r p hp g).isoPullback
    have h₁ : ((baseChangeIso r p hp g).hom ≫
        projectionOver _ (baseChangeParameter r p hp g)).left ≫ pullback.fst r g =
        pullback.fst (projection r p ≫ r) g ≫ projection r p := by
      simp only [Over.comp_left, projectionOver_left, baseChangeIso, Over.isoMk_hom_left]
      change (e.inv ≫ projection (pullback.snd r g) (baseChangeParameter r p hp g)) ≫
        pullback.fst r g = _
      rw [Category.assoc, ← changeBaseMap_projection pullback.condition (baseChangeParameter_fst r p hp g),
        ← Category.assoc]
      change (e.inv ≫ changeParameterMap r p hp g) ≫ projection r p = _
      rw [← (changeParameter_isPullback r p hp g).isoPullback_hom_fst]
      simpa only [Category.assoc] using
        e.inv_hom_id_assoc (pullback.fst (projection r p ≫ r) g ≫ projection r p)
    exact h₁.trans (show ((Over.pullback g).map (projectionOver r p)).left ≫ pullback.fst r g = _
      from pullback.lift_fst ..).symm
  · exact (Over.w ((baseChangeIso r p hp g).hom ≫
      projectionOver _ (baseChangeParameter r p hp g))).trans
      (Over.w ((Over.pullback g).map (projectionOver r p))).symm

end

private theorem constExp_pre {K L X : SSet.{u}} (i : K ⟶ L) :
    constExp L X ≫ (pre i).app X = constExp K X := by
  rw [constExp, curry_pre_app, whiskerRight_snd, constExp]

private theorem endValues_pre {K L X S : SSet.{u}} (i : K ⟶ L)
    (r : X ⟶ S) (p : L ⊗ S ⟶ X) :
    endValues r p ≫ (ihom B).map ((pre i).app X) = endValues r ((i ▷ S) ≫ p) := by
  apply boundaryExp_hom_ext
  · simp only [Category.assoc, ihom_map_comp_evalAtVertex, endValues, eval_boundaryPair₀,
      reassoc_of% eval_boundaryPair₀, constExp_pre]
  · simp only [Category.assoc, ihom_map_comp_evalAtVertex, endValues, eval_boundaryPair₁,
      reassoc_of% eval_boundaryPair₁, curry_pre_app]

/-- Restrict the fixed diagram of a parametrized relative fat overcategory while
preserving its free cone vertex. -/
def restrictShape {K L X S : SSet.{u}} (i : K ⟶ L) (r : X ⟶ S) (p : L ⊗ S ⟶ X) :
    obj r p ⟶ obj r ((i ▷ S) ≫ p) :=
  assemble (projection r p) (path r p ≫ (ihom I).map ((pre i).app X))
    (by
      rw [Category.assoc, (pre j).naturality ((pre i).app X), ← Category.assoc,
        path_res, Category.assoc, endValues_pre])
    (by
      rw [Category.assoc, ← Functor.map_comp, ← (pre i).naturality r, Functor.map_comp, ← Category.assoc,
        path_base]
      simp only [baseValues, Category.assoc, constExp_natural, reassoc_of% constExp_pre])

/-- Shape restriction preserves the original free vertex. -/
@[reassoc (attr := simp)]
theorem restrictShape_projection {K L X S : SSet.{u}} (i : K ⟶ L)
    (r : X ⟶ S) (p : L ⊗ S ⟶ X) :
    restrictShape i r p ≫ projection r ((i ▷ S) ≫ p) = projection r p :=
  assemble_projection ..

@[reassoc]
private theorem restrictShape_path {K L X S : SSet.{u}} (i : K ⟶ L)
    (r : X ⟶ S) (p : L ⊗ S ⟶ X) :
    restrictShape i r p ≫ path r ((i ▷ S) ≫ p) = path r p ≫ (ihom I).map ((pre i).app X) :=
  assemble_path ..

end
end HigherToposTheory.ParametrizedFatOvercategory
