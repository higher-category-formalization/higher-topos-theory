module

public import HigherToposTheory.Chapter7.InductiveDimensionOne
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Countable closed sums and comparison of small and large inductive dimensions

For [HTT Remark 7.2.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=756),
control successive closed separators and their frontiers. Simultaneous induction on
finite dimension gives the countable closed-sum bound and compares the two inductive
bounds. The numerical corollary includes the empty space and spaces of infinite dimension.
-/

public section

open Set TopologicalSpace

universe u v

namespace HigherToposTheory.InductiveDimensionComparison
open HigherToposTheory
variable {X : Type u} [TopologicalSpace X]

/-- Thicken two disjoint closed sets to disjoint closed neighborhoods in a normal space. -/
theorem exists_disjoint_closed_neighborhoods {Y : Type u} [TopologicalSpace Y] [NormalSpace Y]
    {A B : Set Y} (ca : IsClosed A) (cb : IsClosed B) (d : Disjoint A B) :
    ∃ L R : Set Y, IsClosed L ∧ IsClosed R ∧ Disjoint L R ∧ A ⊆ interior L ∧ B ⊆ interior R := by
  obtain ⟨U,uo,au,cub⟩ := normal_exists_closure_subset ca cb.isOpen_compl
    (fun _ ha hb => Set.disjoint_left.mp d ha hb)
  obtain ⟨V,vo,bv,cvu⟩ := normal_exists_closure_subset cb isClosed_closure.isOpen_compl
    (fun _ hb hu => cub hu hb)
  refine ⟨closure U,closure V,isClosed_closure,isClosed_closure,
    Set.disjoint_left.mpr (fun _ hu hv => cvu hv hu),?_,?_⟩
  · intro x hx
    apply interior_mono (subset_closure : U ⊆ closure U)
    rw [uo.interior_eq]
    exact au hx
  · intro x hx
    apply interior_mono (subset_closure : V ⊆ closure V)
    rw [vo.interior_eq]
    exact bv hx

/-- A single positive-dimensional stage; the wall itself is closed in the
current ambient space, and the strengthened sides are closed in its complement. -/
theorem residual_wall [T3Space X] [SecondCountableTopology X] {n : ℕ}
    {A B C : Set X} (ca : IsClosed A) (cb : IsClosed B) (cc : IsClosed C)
    (dis : Disjoint A B) (ind : HasLargeInductiveDimLE C (n+1)) :
    ∃ D : Set X, IsClosed D ∧ D ⊆ C ∧ HasLargeInductiveDimLE D n ∧
      Disjoint D (A ∪ B) ∧ ∃ L R : Set (Dᶜ : Set X),
      IsClosed L ∧ IsClosed R ∧ Disjoint L R ∧
      Subtype.val ⁻¹' A ⊆ interior L ∧ Subtype.val ⁻¹' B ⊆ interior R ∧
      Subtype.val ⁻¹' C ⊆ interior L ∪ interior R := by
  let f : C → X := Subtype.val
  have cf : Continuous f := continuous_subtype_val
  obtain ⟨O,oo,ao,cob⟩ := normal_exists_closure_subset (ca.preimage cf)
    (cb.preimage cf).isOpen_compl (fun _ ha hb => Set.disjoint_left.mp dis ha hb)
  obtain ⟨V,vo,av,vo',vd⟩ := ind (f ⁻¹' A) O (ca.preimage cf) oo ao
  have cvb : closure V ⊆ (f ⁻¹' B)ᶜ := (closure_mono vo').trans cob
  let D := f '' frontier V
  have cD : IsClosed D := cc.isClosedMap_subtype_val _ isClosed_frontier
  have dD : Disjoint D (A ∪ B) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ (ha|hb)
    · exact ((vo.frontier_eq ▸ hx : x ∈ closure V \ V).2) (av ha)
    · exact cvb (frontier_subset_closure hx) hb
  refine ⟨D,cD,?_,vd.of_homeomorph (cc.isClosedEmbedding_subtypeVal.isEmbedding.homeomorphImage (frontier V)),dD,?_⟩
  · rintro _ ⟨x,_,rfl⟩; exact x.property
  let g : (Dᶜ : Set X) → X := Subtype.val
  have cg : Continuous g := continuous_subtype_val
  let A' := g ⁻¹' (A ∪ f '' closure V)
  let B' := g ⁻¹' (B ∪ f '' closure Vᶜ)
  have ca' : IsClosed A' := (ca.union (cc.isClosedMap_subtype_val _ isClosed_closure)).preimage cg
  have cb' : IsClosed B' := (cb.union (cc.isClosedMap_subtype_val _ isClosed_closure)).preimage cg
  have d' : Disjoint A' B' := by
    apply Set.disjoint_left.mpr
    rintro x (ha|⟨p,hp,ep⟩) (hb|⟨q,hq,eq⟩)
    · exact Set.disjoint_left.mp dis ha hb
    · have hqA : f q ∈ A := eq ▸ ha
      rw [closure_compl,vo.interior_eq] at hq
      exact hq (av hqA)
    · exact cvb hp (show f p ∈ B by rwa [ep])
    · have h : p = q := Subtype.val_injective (ep.trans eq.symm)
      apply x.property
      refine ⟨p,?_,ep⟩
      rwa [frontier_eq_closure_inter_closure,Set.mem_inter_iff, and_iff_right hp,h]
  obtain ⟨L,R,cl,cr,dlr,al,br⟩ := exists_disjoint_closed_neighborhoods ca' cb' d'
  refine ⟨L,R,cl,cr,dlr,fun x hx => al (Or.inl hx),fun x hx => br (Or.inl hx),?_⟩
  intro x hx
  let p : C := ⟨x.val,hx⟩
  by_cases hp : p ∈ V
  · exact Or.inl (al (Or.inr ⟨p,subset_closure hp,rfl⟩))
  · exact Or.inr (br (Or.inr ⟨p,subset_closure hp,rfl⟩))

/-- A stage has one open residual and two disjoint relatively closed sides. -/
structure Stage (X : Type u) [TopologicalSpace X] where
  E : Set X
  eo : IsOpen E
  a : Set E
  b : Set E
  ca : IsClosed a
  cb : IsClosed b
  ab : Disjoint a b

private def Stage.left (s : Stage X) := (Subtype.val : s.E → X) '' s.a
private def Stage.right (s : Stage X) := (Subtype.val : s.E → X) '' s.b
private def Stage.li (s : Stage X) := (Subtype.val : s.E → X) '' interior s.a
private def Stage.ri (s : Stage X) := (Subtype.val : s.E → X) '' interior s.b
private theorem Stage.lopen (s : Stage X) : IsOpen s.li :=
  s.eo.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
private theorem Stage.ropen (s : Stage X) : IsOpen s.ri :=
  s.eo.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
private theorem Stage.leftSub (s : Stage X) : s.li ⊆ s.left := image_mono interior_subset
private theorem Stage.rightSub (s : Stage X) : s.ri ⊆ s.right := image_mono interior_subset
private theorem Stage.disjoint (s : Stage X) : Disjoint s.left s.right :=
  (disjoint_image_iff Subtype.val_injective).mpr s.ab

private structure Advance (s t : Stage X) (C W : Set X) : Prop where
  persist : s.E \ W ⊆ t.E
  left : s.left ⊆ t.li
  right : s.right ⊆ t.ri
  cover : t.E ∩ C ⊆ t.li ∪ t.ri

private theorem step_ambient [T3Space X] [SecondCountableTopology X] {k : ℕ} (s : Stage X)
    (C : Set X) (cc : IsClosed C) (h : HasLargeInductiveDimLE ((Subtype.val : s.E → X) ⁻¹' C) (k+1)) :
    ∃ (D : Set s.E), IsClosed D ∧ HasLargeInductiveDimLE D k ∧
      ∃ t : Stage X, Advance s t C (Subtype.val '' D) := by
  classical
  obtain ⟨D,cD,_,dim,d, L,R,cL,cR,dLR,ha,hb,hc⟩ := residual_wall s.ca s.cb
    (cc.preimage continuous_subtype_val) s.ab h
  let Z := (Subtype.val : s.E → X) '' Dᶜ
  let e : (Dᶜ : Set s.E) ≃ₜ Z := Topology.IsEmbedding.subtypeVal.homeomorphImage Dᶜ
  let t : Stage X := ⟨Z,s.eo.isOpenEmbedding_subtypeVal.isOpenMap _ cD.isOpen_compl,
    e '' L, e '' R, e.isClosedMap _ cL, e.isClosedMap _ cR, (disjoint_image_iff e.injective).mpr dLR⟩
  have li (x : (Dᶜ : Set s.E)) (hx : x ∈ interior L) : (x.val.val : X) ∈ t.li := by
    refine ⟨e x, ?_, rfl⟩
    change e x ∈ interior (e '' L)
    rw [← e.image_interior]
    exact ⟨x,hx,rfl⟩
  have ri (x : (Dᶜ : Set s.E)) (hx : x ∈ interior R) : (x.val.val : X) ∈ t.ri := by
    refine ⟨e x, ?_, rfl⟩
    change e x ∈ interior (e '' R)
    rw [← e.image_interior]
    exact ⟨x,hx,rfl⟩
  refine ⟨D,cD,dim,t,?_,?_,?_,?_⟩
  · rintro x ⟨he,hd⟩
    exact ⟨⟨x,he⟩, fun hD => hd ⟨⟨x,he⟩,hD,rfl⟩,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact li (⟨x,fun hd => Set.disjoint_left.mp d hd (Or.inl hx)⟩) (ha hx)
  · rintro _ ⟨x,hx,rfl⟩
    exact ri (⟨x,fun hd => Set.disjoint_left.mp d hd (Or.inr hx)⟩) (hb hx)
  · rintro _ ⟨⟨x,hd,rfl⟩,hCx⟩
    let y : (Dᶜ : Set s.E) := ⟨x, hd⟩
    rcases hc (show y ∈ (Subtype.val : (Dᶜ : Set s.E) → s.E) ⁻¹' ((Subtype.val : s.E → X) ⁻¹' C) from hCx) with hL | hR
    · exact Or.inl (li y hL)
    · exact Or.inr (ri y hR)

/-- The walls are deliberately typed in their respective residuals.  Their
images in X need not be closed. No global-closedness is smuggled into the sum. -/
theorem iterate_walls [T3Space X] [SecondCountableTopology X] {k : ℕ}
    {A B : Set X} (ca : IsClosed A) (cb : IsClosed B) (dis : Disjoint A B)
    (C : ℕ → Set X) (cc : ∀ i, IsClosed (C i)) (cov : ∀ x, ∃ i, x ∈ C i)
    (low : ∀ i (E : Set X), IsOpen E →
      HasLargeInductiveDimLE ((Subtype.val : E → X) ⁻¹' C i) (k+1)) :
    ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧ B ⊆ Uᶜ ∧
    ∃ (E : ℕ → Set X) (D : (i : ℕ) → Set (E i)),
      (∀ i, IsOpen (E i)) ∧ (∀ i, IsClosed (D i)) ∧
      (∀ i, HasLargeInductiveDimLE (D i) k) ∧
      frontier U ⊆ ⋃ i, (Subtype.val : E i → X) '' D i := by
  classical
  let s0 : Stage X := ⟨univ, isOpen_univ, Subtype.val ⁻¹' A, Subtype.val ⁻¹' B,
    ca.preimage continuous_subtype_val, cb.preimage continuous_subtype_val,dis.preimage _⟩
  have next (i : ℕ) (s : Stage X) := step_ambient s (C i) (cc i) (low i s.E s.eo)
  let stepD (i : ℕ) (s : Stage X) := (next i s).choose
  let stepS (i : ℕ) (s : Stage X) := (next i s).choose_spec.2.2.choose
  let st : ℕ → Stage X := Nat.rec s0 stepS
  let W (i : ℕ) := (Subtype.val : (st i).E → X) '' stepD i (st i)
  have adv (i : ℕ) : Advance (st i) (st (i+1)) (C i) (W i) :=
    (next i (st i)).choose_spec.2.2.choose_spec
  let U := ⋃ i, (st i).li
  let V := ⋃ i, (st i).ri
  have monotL : Monotone (fun i => (st i).li) := monotone_nat_of_le_succ
    (fun i => (st i).leftSub.trans (adv i).left)
  have monotR : Monotone (fun i => (st i).ri) := monotone_nat_of_le_succ
    (fun i => (st i).rightSub.trans (adv i).right)
  have uv : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    let m := max i j
    exact Set.disjoint_left.mp (st m).disjoint ((st m).leftSub (monotL (le_max_left i j) hi))
      ((st m).rightSub (monotR (le_max_right i j) hj))
  have au : A ⊆ U := fun x hx => mem_iUnion.mpr ⟨1,(adv 0).left ⟨⟨x,trivial⟩,hx,rfl⟩⟩
  have bv : B ⊆ V := fun x hx => mem_iUnion.mpr ⟨1,(adv 0).right ⟨⟨x,trivial⟩,hx,rfl⟩⟩
  have uo : IsOpen U := isOpen_iUnion (fun i => (st i).lopen)
  have vo : IsOpen V := isOpen_iUnion (fun i => (st i).ropen)
  refine ⟨U,uo,au,fun _ hx hu => Set.disjoint_left.mp uv hu (bv hx),fun i => (st i).E,
    fun i => stepD i (st i),fun i => (st i).eo,fun i => (next i (st i)).choose_spec.1,
    fun i => (next i (st i)).choose_spec.2.1,?_⟩
  intro x hx
  change x ∈ ⋃ i, W i
  by_contra noW
  have persist (i : ℕ) : x ∈ (st i).E := by
    induction i with
    | zero => exact Set.mem_univ x
    | succ i ih => exact (adv i).persist ⟨ih,fun h => noW (mem_iUnion.mpr ⟨i,h⟩)⟩
  obtain ⟨i, hC⟩ := cov x
  rcases (adv i).cover ⟨persist (i+1),hC⟩ with hu | hv
  · exact (uo.frontier_eq ▸ hx : x ∈ closure U \ U).2 (mem_iUnion.mpr ⟨i+1,hu⟩)
  · exact Set.disjoint_left.mp (uv.frontier_left vo) hx (mem_iUnion.mpr ⟨i+1,hv⟩)

private theorem large_closedEmbedding {Y : Type u} [TopologicalSpace Y] {g : Y → X}
    (hg : Topology.IsClosedEmbedding g) {n} (h : HasLargeInductiveDimLE X n) :
    HasLargeInductiveDimLE Y n := (h.of_isClosed hg.isClosed_range).of_homeomorph hg.isEmbedding.toHomeomorph.symm

private theorem open_exhaust [T3Space X] [SecondCountableTopology X]
    (E : Set X) (oe : IsOpen E) :
    ∃ F : ℕ → Set X, (∀ i, IsClosed (F i)) ∧ E = ⋃ i, F i := by
  classical
  cases isEmpty_or_nonempty E with
  | inl he =>
    refine ⟨fun _ => ∅,fun _ => isClosed_empty,?_⟩
    have e : E = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x hx => he.false ⟨x,hx⟩)
    simpa using e
  | inr ne =>
    have one (x : E) : ∃ F : Set X, x.val ∈ interior F ∧ IsClosed F ∧ F ⊆ E := by
      obtain ⟨F,fh,cf,fe⟩ := exists_mem_nhds_isClosed_subset (oe.mem_nhds x.property)
      exact ⟨F,mem_interior_iff_mem_nhds.mpr fh,cf,fe⟩
    choose F fi fc fe using one
    obtain ⟨g,hg⟩ := (HereditarilyLindelofSpace.isLindelof E).indexed_countable_subcover
      (fun x : E => interior (F x)) (fun _ => isOpen_interior)
      (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,fi _⟩)
    refine ⟨fun n => F (g n),fun n => fc (g n),Set.Subset.antisymm ?_ (iUnion_subset fun n => fe (g n))⟩
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hg hx)
    exact mem_iUnion.mpr ⟨n,interior_subset hn⟩

private theorem decompose_wall [T3Space X] [SecondCountableTopology X] {E : Set X} (oe : IsOpen E)
    {D : Set E} (cd : IsClosed D) {k} (hd : HasLargeInductiveDimLE D k) :
    ∃ F : ℕ → Set X, (∀ j, IsClosed (F j)) ∧ (∀ j, HasLargeInductiveDimLE (F j) k) ∧
      (Subtype.val : E → X) '' D = ⋃ j, F j := by
  classical
  let W := (Subtype.val : E → X) '' D
  have hW : HasLargeInductiveDimLE W k := hd.of_homeomorph (Topology.IsEmbedding.subtypeVal.homeomorphImage D)
  obtain ⟨K,cK,hK⟩ := isClosed_induced_iff.mp cd
  obtain ⟨J,cJ,eJ⟩ := open_exhaust E oe
  let F (i : ℕ) := J i ∩ K
  have cF (i) : IsClosed (F i) := (cJ i).inter cK
  have jE (i : ℕ) : J i ⊆ E := eJ ▸ subset_iUnion J i
  have sub (i : ℕ) : F i ⊆ W := by
    rintro x ⟨hj,hk⟩
    refine ⟨⟨x,jE i hj⟩,?_,rfl⟩
    rw [← hK]
    exact hk
  refine ⟨F,cF,?_,Set.Subset.antisymm ?_ (iUnion_subset sub)⟩
  · intro i
    let g : F i → W := Set.inclusion (sub i)
    have hg : Topology.IsClosedEmbedding g :=
      Topology.IsClosedEmbedding.of_comp Topology.IsEmbedding.subtypeVal (cF i).isClosedEmbedding_subtypeVal
    exact large_closedEmbedding hg hW
  · rintro _ ⟨x,hx,rfl⟩
    have he := (show E ⊆ ⋃ i, J i from le_of_eq eJ) x.property
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    exact mem_iUnion.mpr ⟨i,hi,show x.val ∈ K by change x ∈ Subtype.val ⁻¹' K; rwa [hK]⟩

private theorem small_embedding {Y : Type u} [TopologicalSpace Y] {f : Y → X}
    (hf : Topology.IsEmbedding f) {k} (h : HasSmallInductiveDimLE X k) :
    HasSmallInductiveDimLE Y k := (h.of_subtype (range f)).of_homeomorph hf.toHomeomorph.symm

private theorem small_trace {E F : Set X} {k} (hF : HasSmallInductiveDimLE F k) :
    HasSmallInductiveDimLE ((Subtype.val : E → X) ⁻¹' F) k := by
  let f : ((Subtype.val : E → X) ⁻¹' F) → F := fun x => ⟨x.val.val,x.property⟩
  have emb : Topology.IsEmbedding f := by
    apply Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    change Topology.IsEmbedding ((Subtype.val : E → X) ∘ Subtype.val)
    exact Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  exact small_embedding emb hF

/-- Countable closed sums whose pieces have small inductive dimension ≤ k
have large inductive dimension ≤ k, on regular second-countable T₁ spaces. -/
private def SumBound (k : ℕ) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [T3Space Y] [SecondCountableTopology Y]
    (C : ℕ → Set Y), (∀ i, IsClosed (C i)) → (∀ y, ∃ i, y ∈ C i) →
    (∀ i, HasSmallInductiveDimLE (C i) k) → HasLargeInductiveDimLE Y k

private def Compare (k : ℕ) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [T3Space Y] [SecondCountableTopology Y],
    HasSmallInductiveDimLE Y k → HasLargeInductiveDimLE Y k

private theorem compare_succ {k : ℕ} (prev : SumBound.{u} k) : Compare.{u} (k+1) := by
  intro Y topo t3 ct h
  cases isEmpty_or_nonempty Y with
  | inl he => exact HasLargeInductiveDimLE.of_isEmpty _
  | inr ne =>
    intro K O ck oo incl
    obtain ⟨U,uo,ku,ou,v,h0,cover⟩ := HigherToposTheory.InductiveDimension.frontier_cover_of_basis
      (fun F => HasSmallInductiveDimLE F k) h ck oo.isClosed_compl
      (Set.disjoint_left.mpr (fun _ hx hc => hc (incl hx)))
    refine ⟨U,uo,ku,fun x hx => by by_contra ho; exact ou ho hx,?_⟩
    let C (i : ℕ) : Set (frontier U) := Subtype.val ⁻¹' frontier (v i)
    apply prev (frontier U) C (fun _ => isClosed_frontier.preimage continuous_subtype_val)
    · intro x
      obtain ⟨i, hi⟩ := mem_iUnion.mp (cover x.property)
      exact ⟨i,hi⟩
    · intro i
      exact small_trace (h0 i)

private theorem sum_succ {k : ℕ} (prev : SumBound.{u} k) (comp : Compare.{u} (k+1)) :
    SumBound.{u} (k+1) := by
  classical
  intro Y topo t3 ct C cc cover h A O ca oo incl
  obtain ⟨U,uo,au,ou,E,D,eo,cd,hd,fr⟩ := iterate_walls ca oo.isClosed_compl
    (Set.disjoint_left.mpr (fun _ hx hO => hO (incl hx))) C cc cover
    (fun i S _ => comp _ (small_trace (E := S) (h i)))
  choose F fc fd fe using fun i => decompose_wall (eo i) (cd i) (hd i)
  let G (j : ℕ) := F (Nat.unpair j).1 (Nat.unpair j).2
  refine ⟨U,uo,au,fun x hx => by by_contra ho; exact ou ho hx,?_⟩
  apply prev (frontier U) (fun j => Subtype.val ⁻¹' G j)
    (fun j => (fc _ _).preimage continuous_subtype_val)
  · intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp (fr x.property)
    rw [fe i] at hi
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi
    refine ⟨Nat.pair i j,?_⟩
    change x.val ∈ F _ _
    simpa only [Nat.unpair_pair] using hj
  · intro j
    exact small_trace ((fd _ _).hasSmallInductiveDimLE)

private theorem all_bounds (k : ℕ) : Compare.{u} k ∧ SumBound.{u} k := by
  induction k with
  | zero =>
    have z : Compare.{u} 0 := fun Y _ _ _ h =>
      (hasSmallInductiveDimLE_zero_iff_hasLargeInductiveDimLE_zero_of_lindelof Y).mp h
    refine ⟨z,?_⟩
    intro Y t t3 ct C cc cv h
    apply HigherToposTheory.InductiveDimension.sep0_iff_large_zero.mp
    exact HigherToposTheory.InductiveDimension.sep0_closed_iUnion C cc cv
      (fun i => HigherToposTheory.InductiveDimension.sep0_iff_large_zero.mpr (z _ (h i)))
  | succ k ih => exact ⟨compare_succ ih.2,sum_succ ih.2 (compare_succ ih.2)⟩

theorem small_iff_large [T3Space X] [SecondCountableTopology X] (k : ℕ) :
    HasSmallInductiveDimLE X k ↔ HasLargeInductiveDimLE X k :=
  ⟨(all_bounds k).1 X,HasLargeInductiveDimLE.hasSmallInductiveDimLE⟩

theorem large_closed_sum [T3Space X] [SecondCountableTopology X] {k : ℕ}
    (C : ℕ → Set X) (cc : ∀ i, IsClosed (C i)) (cv : ∀ x, ∃ i, x ∈ C i)
    (h : ∀ i, HasLargeInductiveDimLE (C i) k) : HasLargeInductiveDimLE X k :=
  (all_bounds k).2 X C cc cv (fun i => (h i).hasSmallInductiveDimLE)

theorem small_iff_large_separable_metrizable [MetrizableSpace X] [SeparableSpace X] (k : ℕ) :
    HasSmallInductiveDimLE X k ↔ HasLargeInductiveDimLE X k := by
  let : UniformSpace X := TopologicalSpace.pseudoMetrizableSpaceUniformity X
  have : (uniformity X).IsCountablyGenerated := pseudoMetrizableSpaceUniformity_countably_generated X
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  exact small_iff_large k

/-- The Book's numerical invariants agree, including the empty-space bottom
value and the top value when no finite bound exists. -/
theorem smallInductiveDim_eq_largeInductiveDim_separable_metrizable
    [MetrizableSpace X] [SeparableSpace X] :
    smallInductiveDim X = largeInductiveDim X := by
  simp only [smallInductiveDim, largeInductiveDim, small_iff_large_separable_metrizable]

end HigherToposTheory.InductiveDimensionComparison
