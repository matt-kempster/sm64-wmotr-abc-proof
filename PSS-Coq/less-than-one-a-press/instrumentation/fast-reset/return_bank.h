#pragma once
#include "../late-1042/search/motion.h"

struct Record {
    int id,t,w;
    string src;
    M m;
};

// Decode each controller-bank row up to its initial floor. Later fields
// have unrelated metadata. "line" below is zero based within the raw file.
inline vector<Record> readStarts(){
    vector<string> files;
    for(int t:{3601,3602,3603,3607})files.push_back("air1026/sample"+to_string(t));
    for(string prefix:{"starts","coast"})for(int row:{1,9043,14485})
        files.push_back("movement1512/"+prefix+to_string(row));
    for(string f:{"fast1001/rows","air1044/starts","angled-downhill/gen.starts",
            "angled-downhill/all.starts","before1190/variants","late-branches/short",
            "positive-join/kicks","positive-join/varied","fork-kick/kick","into-1194/new",
            "into-1194/delay","into-1194/exact","access1181/fresh","lip-early/starts",
            "lip-early/fine","short1190/new","short1190/fine","short1190/cam",
            "short1190/zoom","join1041/fresh","lip-walk/both","side1026/walk",
            "side1026/lip-jump","walk1205/aim","walk1205/zoom","walk1205/lip-attack",
            "walk1205/neighborhood","walk1205/other","walk1205/outer"})files.push_back(f);
    vector<Record> records;
    for(string f:files){
        ifstream in("../"+f);assert(in);
        string line;
        int id=0;
        while(getline(in,line)){
            Record r{};
            r.src=f;r.id=id++;
            istringstream s(line);
            if(f=="fast1001/rows")s>>r.src>>r.t>>r.id;
            else if(f.find("air1026/")==0){
                int n,x,y;s>>n>>x>>y;r.t=3608;
            }else{
                string tmp;
                int skip=f.find("movement1512/")==0?4:f=="lip-walk/both"?5:7;
                for(int i=0;i<skip;++i)s>>tmp;
                s>>r.t;
            }
            auto& m=r.m;
            s>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            assert(s && r.t>3500);
            records.push_back(r);
        }
    }
    return records;
}
